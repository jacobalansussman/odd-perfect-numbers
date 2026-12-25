#!/usr/bin/env python3
"""Local validation for Prove2.me DAG package (no external API calls).

Checks:
1. dag_spec.json schema, env pin (0df444a360eaa60ab8c11dca51a86af692955474), ordering.
2. Staged Theorems/Thm_*.lean and Solutions/Sol_*.lean match dag_spec.json exactly.
3. Zero custom definitions in theorem statements (`stmt`), zero `OddPerfect.*` imports,
   and zero forbidden cheat tokens in `Sol_*.lean` (`sorry`, `admit`, `axiom`, `unsafe`,
   `implemented_by`, `native_decide`, `sorryAx`, `ofReduceBool`).
4. Namespace & theorem signature alignment between `Thm_*.lean` and `Sol_*.lean`.
5. Optional `--lake-dir <path>` compiles every `Thm_*` (including building `Theorems.Thm_*`
   .olean files for the master theorem) and every `Sol_*` under `leanprover/lean4:v4.33.1`.
"""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

EXPECTED_ENV = "0df444a360eaa60ab8c11dca51a86af692955474"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CHEAT_RE = re.compile(
    r"(?:^|\s)(?:sorry|admit|axiom|unsafe|implemented_by|native_decide|sorryAx|ofReduceBool)\b"
)


def strip_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    return text


def extract_theorem_sig(text: str, thm_name: str) -> str:
    m = re.search(rf"\btheorem\s+{re.escape(thm_name)}\b(.*?):=", text, flags=re.S)
    if not m:
        raise ValueError(f"Could not locate `theorem {thm_name} ... :=`")
    return re.sub(r"\s+", " ", m.group(1)).strip()


def validate_static(root: Path) -> dict:
    spec_path = root / "dag_spec.json"
    spec = json.loads(spec_path.read_text(encoding="utf-8"))
    assert spec["env"] == EXPECTED_ENV, f"Unexpected env {spec['env']} != {EXPECTED_ENV}"
    assert spec["ns"] == "OddPerfect"
    assert spec["theorems"], "No theorems in dag_spec.json"
    names = [t["name"] for t in spec["theorems"]]
    assert names[-1] == spec["headline"], "Headline must be the last theorem (DAG leaves first)"

    for t in spec["theorems"]:
        tname = t["name"]
        short = tname.replace(".", "_")
        leaf = tname.split(".")[-1]
        thm_file = root / "staged" / "Theorems" / f"Thm_{short}.lean"
        sol_file = root / "staged" / "Solutions" / f"Sol_{short}.lean"
        assert thm_file.is_file(), f"Missing {thm_file}"
        assert sol_file.is_file(), f"Missing {sol_file}"

        expected_thm = t["preamble"] + "\n\n" + t["stmt"] + "\n"
        actual_thm = thm_file.read_text(encoding="utf-8")
        assert actual_thm == expected_thm, f"Mismatch between {thm_file} and dag_spec.json"

        actual_sol = sol_file.read_text(encoding="utf-8")
        assert actual_sol == t["sol"], f"Mismatch between {sol_file} and dag_spec.json"

        # Zero OddPerfect.* imports anywhere
        assert "OddPerfect." not in t["preamble"], f"Forbidden OddPerfect.* import in {thm_file}"
        assert "import OddPerfect" not in actual_sol, f"Forbidden OddPerfect import in {sol_file}"

        # Namespace check in Thm_*
        assert f"namespace {spec['ns']}" in t["stmt"] and f"end {spec['ns']}" in t["stmt"], (
            f"Missing namespace {spec['ns']} in {thm_file}"
        )
        assert f"namespace {spec['ns']}" not in actual_sol, (
            f"Sol file {sol_file} must declare top-level `theorem solution`, not namespace {spec['ns']}"
        )

        # Cheat token check in Sol_*
        cleaned_sol = strip_comments(actual_sol)
        m_cheat = CHEAT_RE.search(cleaned_sol)
        assert m_cheat is None, f"Forbidden cheat token in {sol_file}: {m_cheat.group(0)!r}"

        # Exact signature match between Thm_* and Sol_*
        sig_thm = extract_theorem_sig(actual_thm, leaf)
        sig_sol = extract_theorem_sig(actual_sol, "solution")
        assert sig_thm == sig_sol, (
            f"Signature mismatch for {tname}:\n  Thm: {sig_thm}\n  Sol: {sig_sol}"
        )

    print(f"[STATIC OK] Verified {len(spec['theorems'])} theorem/solution pairs against {EXPECTED_ENV}")
    return spec


def compile_in_lake(root: Path, spec: dict, lake_dir: Path) -> None:
    theorems_dst = lake_dir / "Theorems"
    solutions_dst = lake_dir / "Solutions"
    theorems_dst.mkdir(parents=True, exist_ok=True)
    solutions_dst.mkdir(parents=True, exist_ok=True)

    # Copy all staged Theorems/*.lean into lake_dir/Theorems/
    for p in sorted((root / "staged" / "Theorems").glob("*.lean")):
        shutil.copy2(p, theorems_dst / p.name)
    for p in sorted((root / "staged" / "Solutions").glob("*.lean")):
        shutil.copy2(p, solutions_dst / p.name)

    # Ensure lakefile.toml has a `Theorems` lean_lib so `import Theorems.Thm_*` resolves after lake build
    lakefile = lake_dir / "lakefile.toml"
    lf_text = lakefile.read_text(encoding="utf-8")
    if 'name = "Theorems"' not in lf_text:
        lf_text += '\n[[lean_lib]]\nname = "Theorems"\n'
        lakefile.write_text(lf_text, encoding="utf-8")

    # Build Theorems.* .oleans (note: Thm_* files contain `sorry`, which emits warning unless ignored)
    leaf_mods = [
        f"Theorems.Thm_{t['name'].replace('.', '_')}"
        for t in spec["theorems"]
    ]
    print(f"[LAKE BUILD] Building {len(leaf_mods)} Thm modules in {lake_dir} ...")
    subprocess.run(["lake", "build", *leaf_mods], cwd=lake_dir, check=True)

    # Verify every Thm_*.lean directly with `lake env lean`
    for t in spec["theorems"]:
        short = t["name"].replace(".", "_")
        tf = f"Theorems/Thm_{short}.lean"
        print(f"  [THM] lake env lean {tf}")
        subprocess.run(["lake", "env", "lean", tf], cwd=lake_dir, check=True)

    # Verify every Sol_*.lean with -DwarningAsError=true (zero sorry, zero warnings)
    for t in spec["theorems"]:
        short = t["name"].replace(".", "_")
        sf = f"Solutions/Sol_{short}.lean"
        print(f"  [SOL] lake env lean -DwarningAsError=true {sf}")
        subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", sf],
            cwd=lake_dir,
            check=True,
        )

    print(f"[COMPILE OK] All {len(spec['theorems'])} Thm_* and Sol_* verified under Lake!")
    verify_end_to_end_replay(root, spec, lake_dir)


def verify_end_to_end_replay(root: Path, spec: dict, lake_dir: Path) -> None:
    """Compile a temporary end-to-end replay substituting proved Sol_* leaves for sorry stubs,
    compose the master theorem, and verify #print axioms has zero sorryAx."""
    ns = spec["ns"]
    theorems = spec["theorems"]
    leaves = theorems[:-1]
    master = theorems[-1]
    assert master["name"] == spec["headline"]

    base_lean_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=lake_dir, text=True
    ).strip()
    lean_bin = subprocess.check_output(
        ["lake", "env", "which", "lean"], cwd=lake_dir, text=True
    ).strip()

    lake_build_lib = (lake_dir / ".lake" / "build" / "lib" / "lean").resolve()
    dep_paths = [
        p for p in base_lean_path.split(os.pathsep)
        if p and Path(p).resolve() != lake_build_lib
    ]

    with tempfile.TemporaryDirectory(prefix="prove2me_replay_") as tmp_str:
        tmp_dir = Path(tmp_str)
        replay_thms_dir = tmp_dir / "Theorems"
        replay_thms_dir.mkdir(parents=True, exist_ok=True)

        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([str(tmp_dir), *dep_paths])

        print(f"[REPLAY] Compiling {len(leaves)} proved leaves in isolated temp dir (excluding stub .oleans) ...")
        for t in leaves:
            short = t["name"].replace(".", "_")
            leaf = t["name"].split(".")[-1]
            sol_src = (root / "staged" / "Solutions" / f"Sol_{short}.lean").read_text(encoding="utf-8")
            assert "\ntheorem solution" in sol_src, f"Missing `theorem solution` in Sol_{short}.lean"
            replay_src = (
                sol_src.replace("\ntheorem solution", f"\nnamespace {ns}\n\ntheorem {leaf}", 1)
                + f"\nend {ns}\n"
            )
            lean_file = replay_thms_dir / f"Thm_{short}.lean"
            olean_file = replay_thms_dir / f"Thm_{short}.olean"
            lean_file.write_text(replay_src, encoding="utf-8")
            subprocess.run(
                [lean_bin, "-DwarningAsError=true", "-o", str(olean_file), str(lean_file)],
                cwd=tmp_dir,
                env=env,
                check=True,
            )

        m_short = master["name"].replace(".", "_")
        m_leaf = master["name"].split(".")[-1]
        m_sol = (root / "staged" / "Solutions" / f"Sol_{m_short}.lean").read_text(encoding="utf-8")
        assert "\ntheorem solution" in m_sol
        axioms_cmds = "\n".join(f"#print axioms {t['name']}" for t in theorems)
        master_replay_src = (
            m_sol.replace("\ntheorem solution", f"\nnamespace {ns}\n\ntheorem {m_leaf}", 1)
            + f"\nend {ns}\n\n{axioms_cmds}\n"
        )
        master_file = tmp_dir / "MasterReplay.lean"
        master_file.write_text(master_replay_src, encoding="utf-8")

        print(f"[REPLAY] Compiling MasterReplay.lean with -DwarningAsError=true and checking #print axioms ...")
        res = subprocess.run(
            [lean_bin, "-DwarningAsError=true", str(master_file)],
            cwd=tmp_dir,
            env=env,
            capture_output=True,
            text=True,
        )
        combined = (res.stdout or "") + (res.stderr or "")
        if res.returncode != 0:
            raise RuntimeError(f"MasterReplay failed (exit {res.returncode}):\n{combined}")
        assert "sorryAx" not in combined, f"Found sorryAx in MasterReplay output:\n{combined}"

        for t in theorems:
            tname = t["name"]
            m_no = re.search(rf"'{re.escape(tname)}'\s+does not depend on any axioms", combined)
            m_ax = re.search(rf"'{re.escape(tname)}'\s+depends on axioms:\s*\[([^\]]*)\]", combined, flags=re.S)
            if m_no:
                axioms = set()
            elif m_ax:
                axioms = {a.strip() for a in m_ax.group(1).split(",") if a.strip()}
            else:
                raise AssertionError(f"Missing `#print axioms` output for {tname}:\n{combined}")
            extra = axioms - ALLOWED_AXIOMS
            assert not extra, f"Forbidden axioms for {tname}: {extra}"
            print(f"  [AXIOMS OK] {tname}: {sorted(axioms)}")

    print(f"[REPLAY OK] End-to-end master composition verified with ZERO sorryAx across all {len(theorems)} theorems!")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--lake-dir", type=Path, default=None, help="Cached Lean v4.33.1 Lake workspace")
    args = parser.parse_args()

    root = Path(__file__).resolve().parents[1]
    spec = validate_static(root)
    if args.lake_dir is not None:
        compile_in_lake(root, spec, args.lake_dir.resolve())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

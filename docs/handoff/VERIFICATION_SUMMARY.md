# Verification Summary — Odd Perfect Numbers (`PR 1` & `PR 2`)

- **Date**: 2026-12-24
- **Execution Environment**: Remote Linux x86_64 verification host (for Lean 4, `leanchecker`, `lake comparator`, and TeX Live builds)
- **Toolchains Used**:
  - Main Lean library & Palomar: `leanprover/lean4:v4.37.1`, Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`
  - Unconditional `abc/` specialization: `leanprover/lean4:v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, `openai/math` @ `25d68c071b4859f800ddbe07a3d51f37830104d2`
  - Prove2.me DAG target: `leanprover/lean4:v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`
  - LaTeX: TeX Live 2023/Debian `pdfTeX 3.141592653-2.6-1.40.25`, `LaTeX2e <2023-11-01>`, `amsart 2020/05/29 v2.20.6`

---

## 1. PR 1 Verification (`gemini/handoff-01-lean-cleanup-and-license`, `1a74471a11cdf310c459b27041abe02ba75e7298` / `15caa837eff5e85da12c31533b45bc0783b6354e`)

### 1.1 Token-Equivalence & Static Hygiene
- **Token-equivalence check** (`docs/handoff/logs/pr1_token_equiv.log`):
  - Lexed `--` line comments, nested `/- ... -/` block comments (`/--`, `/-!`), strings, chars, and `«...»` identifiers across all 14 modified `.lean` files vs `ff93f40301eccaeb16d9867a789dee0ab0166010`.
  - Result: **`14/14` modified `.lean` files have `0` executable Lean token changes** (`PASS`).
- **Static hygiene scan** (`docs/handoff/logs/pr1_hygiene.log`):
  - Scanned all 48 `.lean` files in `lean/OddPerfect/Paper/` plus `abc/V79Unconditional/Main.lean` for `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `native_decide`, `sorryAx`, `ofReduceBool` outside comments/strings.
  - Result: **`0` code matches** (`PASS`).

### 1.2 Main Lean Project (`lean/`, `v4.37.1`)
| Command | Exit Code | Key Result |
| --- | --- | --- |
| `lake build OddPerfect.Paper.PaperAudit` | `0` | `Build completed successfully (6764 jobs)` |
| `python3 verification/check.py lean` | `0` | `BSplit24: 607 constructors`; `BSplit246: 538 constructors`; `leanchecker succeeded for OddPerfect.Paper.PaperAudit`; `lean: 454 distinct declarations match the report` (axioms $\subseteq$ `[propext, Classical.choice, Quot.sound]`) |
| `lake env leanchecker --verbose --fresh OddPerfect.Paper.PaperAudit` | `0` | `replaying OddPerfect.Paper.PaperAudit with --fresh` (~25m55s) |

### 1.3 Unconditional `abc/` Project (`abc/`, `v4.34.1`, `openai/math@25d68c07`)
| Command | Exit Code | Key Result |
| --- | --- | --- |
| `python3 abc/prepare.py <local-openai-math-checkout>` | `0` | Verified all 570 `upstream.sha256` digests and staged `MultiplierTransferOddPerfectV79.lean` |
| `python3 verification/check.py abc` | `0` | `leanchecker succeeded for V79Unconditional.Main`; `abc: 3 distinct declarations match the report` (`oai_explicit_abc_discharges_ABC1001`, `odd_perfect_five_sixteenths_unconditional`, `prime_multiplier_transfer_unconditional`, axioms `[Classical.choice, Quot.sound, propext]`) |
| `lake env leanchecker --verbose --fresh V79Unconditional.Main` | `0` | `replaying V79Unconditional.Main with --fresh` (~69m fresh replay) |

---

## 2. PR 2 Verification (`gemini/handoff-02-manuscript-audit-launch-handoff`)

### 2.1 Branch Disjointness & Protected Artifacts
- `git diff --name-only origin/main` touches **zero** files in `{LICENSE, lean/OddPerfect/Paper/*.lean}`.
- `verification/lean-axioms.tsv` and `verification/abc-axioms.tsv` are **byte-identical** to `main`.

### 2.2 Manuscript Build (`make paper`)
- **Command**: `make paper` (`cd paper && pdflatex -interaction=nonstopmode -halt-on-error main.tex && bibtex main && pdflatex -interaction=nonstopmode -halt-on-error main.tex && pdflatex -interaction=nonstopmode -halt-on-error main.tex && cp paper/main.pdf PrimeDivisors.pdf`)
- **Exit code**: `0`
- **Output**: `Output written on main.pdf (43 pages, 699100 bytes).`
- **Log scan (`paper/main.log`)**: `0` errors, `0` LaTeX warnings, `0` `Overfull`/`Underfull` box warnings, `0` unresolved `??` refs/citations.

### 2.3 Exact Arithmetic Checks (`examples/deletion.py`)

`python3 examples/deletion.py 29645` (exit code `0`):
```text
m = 29645
factorization = {5: 1, 7: 2, 11: 2}
I = 6498/4235
D = 4235
H = 77
denominator_conjecture_holds_here = True
in_section_11_domain = True
Q = 5
A = 3249
b = 49
E = 0
square_numerator = True
square_conjecture_counterexample = False
```

`python3 examples/deletion.py 693693` (exit code `0`):
```text
m = 693693
factorization = {3: 2, 7: 2, 11: 2, 13: 1}
I = 722/363
D = 363
H = 231
denominator_conjecture_holds_here = True
in_section_11_domain = True
Q = 13
A = 361
b = 9
E = 0
square_numerator = True
square_conjecture_counterexample = False
candidate_regular_component = 361
sigma_of_candidate = 381
perfect_completion = False
```

### 2.4 Launch Package Validation (`launch/`, Zero External Submissions)

#### Palomar (`launch/palomar/`, `v4.37.1`)
Verified on an isolated copy on the remote Linux x86_64 verification host with `bash scripts/verify.sh` (exit code `0`):
1. `python3 scripts/check-lean-sources.py`: exit `0` (all `.lean` files have `module` headers, valid UTF-8, `<= 10,000` lines, 0 symlinks).
2. `ruby scripts/validate-formalization.rb formalization.yaml`: exit `0` (`v0.4`, `Apache-2.0`, 0 `TEMPLATE` values).
3. Zero-cheat scan excluding `Challenge.lean` (plus unscrubbed-comment scan): `0` matches.
4. `lake build OddPerfectPalomar Challenge Solution Statement Compare`: exit `0` (`6722` jobs).
5. `lake env lean -DautoImplicit=false -DwarningAsError=true` on `Statement.lean`, `OddPerfectPalomar.lean`, `Solution.lean`, `Compare.lean`: exit `0`.
6. `lake env leanchecker --verbose --fresh Compare`: exit `0` (`replaying Compare with --fresh`).
7. `lake comparator --inadvisably-no-sandbox --config "$tmp_cfg"` (`4245` Challenge jobs, `bwrap` absent on host): exit `0`
   - `con-ron: accepted 21603 declarations (--verified)` -> `con-ron kernel accepts the solution`
   - `nanoda kernel accepts the solution`
   - `Lean default kernel accepts the solution`
   - `Your solution is okay!`
8. **Scope**: `OddPerfect.Palomar.odd_perfect_five_sixteenths_from_explicit_abc` takes the explicit `abc` bound as a hypothesis; unconditional discharge of that hypothesis lives in the separate `abc/` project (`v4.34.1`, `V79Unconditional.Main`).

#### Prove2.me (`launch/prove2me/`, `v4.33.1`, Mathlib `0df444a3`)
Verified via `python3 launch/prove2me/scripts/validate_local.py --lake-dir <v4.33.1-lake-cache>` on the remote Linux x86_64 verification host (exit code `0`):
- **Architecture**: Prove2.me stages 8 independent leaf solutions (`Sol_*`) plus 1 DAG master (`Sol_OddPerfect_odd_perfect_local_and_counting_master`) that imports the 8 `Theorems.Thm_*` interfaces for DAG upload.
- **Staged static + Lake checks**: `[STATIC OK] Verified 9 theorem/solution pairs against 0df444a360eaa60ab8c11dca51a86af692955474`; `lake build` of all 9 `Theorems.Thm_*` modules (`1194` jobs); all 9 `Thm_*.lean` checked with `lake env lean`; all 9 `Sol_*.lean` checked with `lake env lean -DwarningAsError=true`.
- **Isolated end-to-end replay (excluding stub `.olean`s)**: `verify_end_to_end_replay` compiles all 8 proved leaf `Sol_*` files into `Theorems/Thm_*.olean` inside a fresh temporary directory (with stub `.lake/build/lib/lean` removed from `LEAN_PATH`), compiles the composed master against those proved `.olean`s with `-DwarningAsError=true`, and asserts via `#print axioms` that **zero `sorryAx`** appears across all 9 theorems:
  - `[AXIOMS OK]` on all 8 leaves + `OddPerfect.odd_perfect_local_and_counting_master`: `['Classical.choice', 'Quot.sound', 'propext']`
  - `[REPLAY OK] End-to-end master composition verified with ZERO sorryAx across all 9 theorems!`

#### Hexagon (`launch/hexagon/`)
- Pure-ASCII check on `launch/hexagon/main.tex`: `152,535` bytes, `0` non-ASCII bytes, byte-identical to `main.tex` inside `launch/hexagon/odd_perfect_numbers_hexagon.zip`.
- Metadata (`hexagon_metadata.json`, `HEXAGON_METADATA.txt`): **DRAFT templates** with `authorshipMode`, `humanUnderstanding`, and `license` set to `SUBMITTER_TO_CONFIRM`, all four confirmation flags (`correctnessConfirmed`, `communityInterestConfirmed`, `citationsConfirmed`, `rightsConfirmed`) cleared to `false`, and `comments` recording `C = 10^82, the largest decimal power that beats 10^1500 via this estimate`.
- Isolated two-pass `pdflatex -interaction=nonstopmode -halt-on-error main.tex` in an empty temporary directory: exit `0`, `Output written on main.pdf (43 pages, 699306 bytes).`, `0` errors, `0` warnings, `0` `??` references.

---

## 3. Concise Log Index (`docs/handoff/logs/`)
- `pr1_token_equiv.log` — 14-file Lean token-equivalence verification log
- `pr1_hygiene.log` — 48-file static cheat-token scan log
- `pr1_check_lean.log` — `verification/check.py lean` output
- `pr1_leanchecker_fresh.log` — `lake env leanchecker --verbose --fresh OddPerfect.Paper.PaperAudit` output
- `pr1_abc_check.log` — `verification/check.py abc` output
- `pr1_abc_leanchecker_fresh.log` — `lake env leanchecker --verbose --fresh V79Unconditional.Main` output
- `deletion_examples.log` — `python3 examples/deletion.py 29645` and `693693` outputs
- `make_paper_summary.log` — `make paper` summary and `paper/main.log` diagnostic check

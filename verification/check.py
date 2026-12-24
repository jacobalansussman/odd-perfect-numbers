"""Rebuild and replay a project, or inspect an existing Lake build log."""
import argparse
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PRINT = re.compile(r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")


def report(log, project):
    if 'Build completed successfully' not in log or re.search(r'^error:', log, re.M):
        raise ValueError("incomplete or failed build")
    declarations = {}
    for name, raw in PRINT.findall(log):
        if project == 'abc' and not name.startswith('V79Unconditional.'):
            continue
        used = {a.strip() for a in raw.split(',') if a.strip()}
        if used - ALLOWED:
            raise ValueError(f"unexpected axioms for {name}: {used - ALLOWED}")
        if name in declarations and used != declarations[name]:
            raise ValueError(f"inconsistent output for {name}")
        declarations[name] = used
    count = {'lean': 454, 'abc': 3}[project]
    if len(declarations) != count:
        raise ValueError(f"read {len(declarations)} distinct declarations, expected {count}")
    lines = ["declaration\taxioms"]
    for name, used in sorted(declarations.items()):
        lines.append(name + '\t' + (', '.join(sorted(used)) or '(none)'))
    return '\n'.join(lines) + '\n'


def certificates():
    folder = ROOT/'lean'/'OddPerfect'/'Paper'
    for length, expected in [('24', [265,44,3,249,46,0]), ('246', [165,85,3,94,149,42])]:
        source = (folder/f'BSplit{length}Cert.lean').read_text()
        kinds = ['brInOut','brRole','leafCol','leafLB','leafUB','leafComp']
        found = [len(re.findall(r'\.' + kind + r'\b', source)) for kind in kinds]
        if found != expected:
            raise ValueError(f"unexpected counts for {length}: {found}")
        print(f"BSplit{length}: {sum(found)} constructors")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('project', choices=('lean','abc'))
    parser.add_argument('--log', type=Path, help='only inspect this existing build log, without replay')
    args = parser.parse_args()
    project = args.project
    folder = ROOT/project
    target = {'lean': 'OddPerfect.Paper.PaperAudit', 'abc': 'V79Unconditional.Main'}[project]
    if project == 'lean':
        certificates()
    else:
        filename = 'MultiplierTransferOddPerfectV79.lean'
        if (folder/'V79Unconditional'/filename).read_bytes() != (ROOT/'lean'/'OddPerfect'/'Paper'/filename).read_bytes():
            raise ValueError("rerun abc/prepare.py to refresh the staged proof")
    if args.log:
        path = args.log
    else:
        path = folder/'.lake'/'project-build.log'
        path.parent.mkdir(exist_ok=True)
        with path.open('w') as stream:
            run = subprocess.run(['lake','build',target],cwd=folder,stdout=stream,
                                 stderr=subprocess.STDOUT,text=True)
        if run.returncode:
            print(f'Build failed. See {path}', file=sys.stderr)
            run.check_returncode()
        subprocess.run(['lake','env','leanchecker',target],cwd=folder,check=True)
        print(f"leanchecker succeeded for {target}")
    with path.open() as stream:
        # Large tactics can emit very long diagnostics. Keep only axiom reports,
        # their continuation lines, and the build status.
        keep = []
        multiline = False
        for line in stream:
            if (multiline or 'depends on axioms:' in line or 'does not depend on any axioms' in line
                    or 'Build completed successfully' in line or line.startswith('error:')):
                keep.append(line)
                multiline = ('depends on axioms:' in line or multiline) and ']' not in line.split('depends on axioms:')[-1]
    actual = report(''.join(keep), project)
    expected = (ROOT/'verification'/f'{project}-axioms.tsv').read_text()
    if actual != expected:
        raise ValueError("declarations or axioms differ from the published report")
    print(f"{project}: {len(actual.splitlines())-1} distinct declarations match the report")


if __name__ == '__main__':
    main()

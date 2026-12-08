"""Check the named Lean queries and an optional fresh transcript against the audit."""
import argparse
from pathlib import Path
import re
import subprocess

KEY = r"PSDEdmonds\.[A-Za-z0-9_]+"
LINE = re.compile(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def outputs(path):
    result = {}
    for line in path.read_text().splitlines():
        hit = LINE.fullmatch(line.strip())
        if not hit:
            continue
        name, raw = hit.groups()
        deps = [a.strip() for a in (raw or "").split(",") if a.strip()]
        if name in result or len(deps) != len(set(deps)) or not set(deps) <= ALLOWED:
            raise ValueError(f"Unexpected or duplicate declaration or dependency: {line}")
        result[name] = frozenset(deps)
    if not result:
        raise ValueError(f"No audit records in {path}")
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--audit', type=Path, default=Path(__file__).with_name('axiom-audit-72.txt'))
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument('--source', type=Path, help='clean git checkout at the certified revision')
    group.add_argument('--queries', type=Path, help='compare a supplied query file without a git checkout')
    p.add_argument('--observed', type=Path, help='fresh output of lake env lean on the query file')
    args = p.parse_args()
    baseline = args.audit.name == 'axiom-audit-51.txt'
    name = 'PSDBaselineAudit.lean' if baseline else 'PSDAudit.lean'
    queryfile = args.queries
    if args.source:
        pin = re.search(r'^(?:Source|Certified source): ([0-9a-f]{40})$',args.audit.read_text(),re.M)
        if not pin:
            raise ValueError('Missing source pin')
        def git(*params):
            return subprocess.check_output(['git','-C',str(args.source),*params],text=True).strip()
        if git('rev-parse','HEAD') != pin.group(1):
            raise ValueError('Wrong source revision')
        if git('status','--porcelain','--untracked-files=normal','--','MatchingPolytope','lakefile.toml','lake-manifest.json','lean-toolchain'):
            raise ValueError('Modified formal sources or dependency pins')
        queryfile=args.source/'MatchingPolytope'/name
    expected=re.findall(rf'^#print axioms ({KEY})$',queryfile.read_text(),re.M)
    audited=outputs(args.audit)
    if not expected or len(expected)!=len(set(expected)) or set(expected)!=set(audited):
        raise ValueError('The list of declarations does not match the audit')
    if args.observed and outputs(args.observed)!=audited:
        raise ValueError('The fresh axiom lists differ from the archived output')
    print(f'PASS: {len(expected)} distinct queries, exact names and allowed dependency sets')


if __name__ == '__main__':
    main()

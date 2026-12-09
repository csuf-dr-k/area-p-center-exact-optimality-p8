"""Assemble the self-contained formal-assembly file (2026-12-03):
   Core.lean (through `end PC`) + Family.lean.part + Robust.lean.part      (= P8Robust without its footer)
 + P8Loc.lean without its `import Mathlib` line                         (the p = 8 checker, namespace P8X)
 + the given parts (Assembly.lean.part, generated data, instance part) + footer.
usage: build_assembly.py --out PATH --footer FOOTER PART1 PART2 ...   (parts relative to parts/ or absolute)"""
import pathlib, sys
here = pathlib.Path(__file__).resolve().parent
root = here.parent
args = sys.argv[1:]
out, foot = None, None
while args and args[0].startswith('--'):
    if args[0] == '--out': out = args[1]
    elif args[0] == '--footer': foot = args[1]
    else: raise SystemExit('unknown option ' + args[0])
    args = args[2:]
assert out and foot
core = (root / 'Core.lean').read_text().split('\nend PC\n')[0] + '\nend PC\n'
fam = (here / 'Family.lean.part').read_text()
rob = (here / 'Robust.lean.part').read_text()
loc = (root / 'P8Loc.lean').read_text()
assert loc.startswith('import Mathlib\n')
loc = loc[len('import Mathlib\n'):]
def rd(n):
    p = pathlib.Path(n)
    return (p if p.is_absolute() else here / n).read_text()
parts = [rd(n) for n in args]
footer = rd(foot)
pathlib.Path(out).write_text(core + fam + rob + '\n' + loc + ''.join(parts) + footer)
print('wrote', out)

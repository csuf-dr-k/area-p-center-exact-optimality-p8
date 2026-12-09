"""Assemble a self-contained proof file = Core.lean (through `end PC`) + parts in order + footer.
Single self-contained file (cross-file imports would need lakefile changes).
usage: build_main.py [--out NAME.lean] [--footer FOOTER.lean.part] PART1 PART2 ...
(defaults: --out P8Main.lean --footer footer.lean.part)"""
import pathlib, sys
here = pathlib.Path(__file__).resolve().parent
root = here.parent
args = sys.argv[1:]
out, foot = 'P8Main.lean', 'footer.lean.part'
while args and args[0].startswith('--'):
    if args[0] == '--out':
        out = args[1]
    elif args[0] == '--footer':
        foot = args[1]
    else:
        raise SystemExit('unknown option ' + args[0])
    args = args[2:]
core = (root / 'Core.lean').read_text().split('\nend PC\n')[0] + '\nend PC\n'
parts = [(here / n).read_text() for n in args]
footer = (here / foot).read_text()
(root / out).write_text(core + ''.join(parts) + footer)
print('wrote', root / out)

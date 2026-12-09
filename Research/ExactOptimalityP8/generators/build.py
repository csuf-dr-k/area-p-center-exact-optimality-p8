#!/usr/bin/env python3
"""Concatenate Lean part files (no import lines) into one self-contained Lean file.

Adapted from Research/ExactOptimalityP9/generators/build.py: an optional `--import MOD` (repeatable) adds
`import MOD` after `import Mathlib` (used for the existing Lake library P8Cert; no lakefile change).

usage: build.py OUT.lean [--import MOD ...] PART1 [PART2 ...]
Parts are paths relative to the problem directory; each part is preceded by a provenance comment.
"""
import sys, hashlib
from pathlib import Path

def main():
    proj = Path(__file__).resolve().parent.parent
    args = sys.argv[1:]
    out = proj / args.pop(0)
    imports = []
    while args and args[0] == '--import':
        args.pop(0); imports.append(args.pop(0))
    chunks = ["import Mathlib\n"] + ["import %s\n" % m for m in imports]
    for p in args:
        src = (proj / p).read_text()
        if any(l.startswith("import ") for l in src.splitlines()):
            raise SystemExit(f"part {p} must not contain import lines")
        h = hashlib.sha256(src.encode()).hexdigest()[:16]
        chunks.append(f"\n/-! ===== part `{p}` (sha256 {h}...) ===== -/\n\n")
        chunks.append(src)
    out.write_text("".join(chunks))
    print("wrote", out.relative_to(proj), sum(len(c) for c in chunks), "bytes")

if __name__ == "__main__":
    main()

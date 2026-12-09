"""Discovery/generator tool (NOT trusted; its output is re-checked by the Lean kernel).

Builds the robust quadtree certificate for p = 8 near the Melissen-Schuur configuration,
mirroring EXACTLY the Boolean tests of the Lean checker (P8R.check / strictOK / contactOK).

usage: python3 -I robustgen.py <h_num> <h_den> [maxdepth] [out.json]
"""
import json, sys
from fractions import Fraction as Fr

# ---- reference configuration (rounded to 6 decimals) ----
A, B, C, D = Fr(208603, 10**6), Fr(155694, 10**6), Fr(179393, 10**6), Fr(246782, 10**6)
CENT = [(A, B), (1 - A, B), (A, 1 - B), (1 - A, 1 - B),
        (C, Fr(1, 2)), (1 - C, Fr(1, 2)), (Fr(1, 2), D), (Fr(1, 2), 1 - D)]
DV = [(-1, 0), (1, 0), (-1, 0), (1, 0), (1, 0), (-1, 0), (0, -1), (0, 1)]
DV = [(Fr(x), Fr(y)) for x, y in DV]
# contact types: (owner, active list, escape direction w)
CONT = [
    (0, [0], (0, 0)), (1, [1], (0, 0)), (2, [2], (0, 0)), (3, [3], (0, 0)),          # corners
    (0, [0, 4], (0, -1)), (1, [1, 5], (0, -1)), (2, [2, 4], (0, 1)), (3, [3, 5], (0, 1)),  # sides
    (6, [0, 6], (1, 0)), (6, [1, 6], (-1, 0)), (7, [2, 7], (1, 0)), (7, [3, 7], (-1, 0)),  # bottom/top
    (4, [4, 6, 7], (-1, 0)), (5, [5, 6, 7], (1, 0)),                                     # middle
]
CONT = [(o, act, (Fr(w[0]), Fr(w[1]))) for o, act, w in CONT]
KAPPA = Fr(1, 20)


def maxAbs(a0, a1, b0, b1):
    return max(a1 - b0, b1 - a0)


def minGap(a0, a1, b0, b1):
    return max(Fr(0), max(a0 - b1, b0 - a1))


def minLin(w, a0, a1, b0, b1):
    return min(w * (a0 - b1), w * (a1 - b0))


def maxSq(r, b):
    return maxAbs(r[0], r[1], b[0], b[1]) ** 2 + maxAbs(r[2], r[3], b[2], b[3]) ** 2


def minSq(r, b):
    return minGap(r[0], r[1], b[0], b[1]) ** 2 + minGap(r[2], r[3], b[2], b[3]) ** 2


def minDot(w, r, b):
    return minLin(w[0], r[0], r[1], b[0], b[1]) + minLin(w[1], r[2], r[3], b[2], b[3])


def inwardOK(w, r):
    return ((w[0] >= 0 or r[0] > 0) and (w[0] <= 0 or r[1] < 1) and
            (w[1] >= 0 or r[2] > 0) and (w[1] <= 0 or r[3] < 1))


def make(h, maxdepth, rhi):
    box = [(x - h, x + h, y - h, y + h) for x, y in CENT]
    # r2lo: largest "nice" value <= min over boxes of minSq from the corner (0,0)
    corner = (Fr(0), Fr(0), Fr(0), Fr(0))
    m = min(minSq(corner, b) for b in box)
    # Rlo rational with 6 decimals, Rlo^2 <= m
    import math
    rlo = Fr(math.floor(math.sqrt(float(m)) * 10**6) - 1, 10**6)
    assert rlo ** 2 <= m
    r2lo, rhi2 = rlo ** 2, rhi ** 2

    def strict(r):
        for i in range(8):
            if maxSq(r, box[i]) < r2lo:
                return i
        return None

    def contact(r):
        for k, (o, act, w) in enumerate(CONT):
            if not inwardOK(w, r):
                continue
            ok = True
            for j in range(8):
                if j == o:
                    ok = KAPPA <= minDot(DV[j], r, box[j])
                elif j in act:
                    ok = 0 < minDot(w, r, box[j])
                else:
                    ok = rhi2 < minSq(r, box[j])
                if not ok:
                    break
            if ok:
                return k
        return None

    stats = {'S': 0, 'C': 0, 'N': 0, 'fail': 0}
    fails = []

    def build(r, depth):
        i = strict(r)
        if i is not None:
            stats['S'] += 1
            return ('S', i)
        k = contact(r)
        if k is not None:
            stats['C'] += 1
            return ('C', k)
        if depth >= maxdepth:
            stats['fail'] += 1
            fails.append([float(v) for v in r])
            return None
        stats['N'] += 1
        xm, ym = (r[0] + r[1]) / 2, (r[2] + r[3]) / 2
        ch = [(r[0], xm, r[2], ym), (xm, r[1], r[2], ym), (r[0], xm, ym, r[3]), (xm, r[1], ym, r[3])]
        sub = [build(c, depth + 1) for c in ch]
        if any(s is None for s in sub):
            return None
        return ('N',) + tuple(sub)

    tree = build((Fr(0), Fr(1), Fr(0), Fr(1)), 0)
    return tree, stats, fails, rlo, rhi


def to_lean(t):
    if t[0] == 'S':
        return '(.S %d)' % t[1]
    if t[0] == 'C':
        return '(.C %d)' % t[1]
    return '(.N ' + ' '.join(to_lean(s) for s in t[1:]) + ')'


if __name__ == '__main__':
    h = Fr(int(sys.argv[1]), int(sys.argv[2]))
    maxdepth = int(sys.argv[3]) if len(sys.argv) > 3 else 16
    rhi = Fr(2604, 10000)
    tree, stats, fails, rlo, rhi = make(h, maxdepth, rhi)
    print('h =', h, float(h), 'Rlo =', rlo, float(rlo), 'Rhi =', float(rhi), 'stats', stats)
    if fails:
        print('first fails:', fails[:6])
    if tree is not None and len(sys.argv) > 4:
        json.dump({'h': [h.numerator, h.denominator], 'rlo': [rlo.numerator, rlo.denominator],
                   'rhi': [rhi.numerator, rhi.denominator], 'tree': to_lean(tree), 'stats': stats},
                  open(sys.argv[4], 'w'))
        print('wrote', sys.argv[4], 'tree chars', len(to_lean(tree)))

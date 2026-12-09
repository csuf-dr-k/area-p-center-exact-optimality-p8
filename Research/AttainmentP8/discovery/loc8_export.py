"""Discovery tool (NOT part of any proof): export the constants of the Python localization node test
(hybrid8 / lagbb8 / nf2 / nf3) to a plain-text file read by the C++ port loc8.cpp, so that both
engines use bit-identical data.  Format: one section per line, "NAME count v1 v2 ...", values %.17g.

usage: python3 -I -u loc8_export.py [out=probe_data/loc8_consts.txt] [ha=0.0025]
"""
import sys, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hybrid8 as HB
import nf3

out = 'probe_data/loc8_consts.txt'; ha = 0.0025; lean = False
for a in sys.argv[1:]:
    if a.startswith('out='): out = a[4:]
    if a.startswith('ha='): ha = float(a[3:])
    if a == 'lean': lean = True      # acceptance boxes = exact Lean P8R.msBox images (rounded inward)

L = HB.LB.R
ACC = HB.build_acceptance(L, ha)
if lean:
    import math
    from fractions import Fraction as Fr
    MSC = [(Fr('0.208603'), Fr('0.155694')), (Fr('0.791397'), Fr('0.155694')), (Fr('0.208603'), Fr('0.844306')),
           (Fr('0.791397'), Fr('0.844306')), (Fr('0.179393'), Fr(1, 2)), (Fr('0.820607'), Fr(1, 2)),
           (Fr(1, 2), Fr('0.246782')), (Fr(1, 2), Fr('0.753218'))]     # P8R.msCenter (REPORT section 6)
    HW = Fr(1, 400)
    LACC = []
    for lo, hi, s_, perm in ACC:
        flo, fhi = [], []
        for k in range(8):                      # labeled facility k carries MS facility perm[k] under symmetry s_
            x, y = MSC[perm[k]]
            if s_ & 1: x, y = y, x               # same symmetry order as hybrid8.build_acceptance
            if s_ & 2: x = 1 - x
            if s_ & 4: y = 1 - y
            for c in (x, y):
                a, b = c - HW, c + HW
                fa, fb = float(a), float(b)
                if Fr(fa) < a: fa = math.nextafter(fa, 1.0)     # inward rounding: [fa, fb] inside [a, b]
                if Fr(fb) > b: fb = math.nextafter(fb, 0.0)
                flo.append(fa); fhi.append(fb)
        flo = np.array(flo); fhi = np.array(fhi)
        assert np.abs((flo + fhi) / 2 - (lo + hi) / 2).max() < 1e-6, 'label mismatch'
        LACC.append((flo, fhi, s_, perm))
    ACC = LACC
lines = []


def put(name, vals):
    v = np.asarray(vals, float).ravel()
    lines.append('%s %d %s' % (name, len(v), ' '.join('%.17g' % x for x in v)))


put('L', [L])
put('MS', HB.LB.MS.ravel())
put('ANCH', HB.ANCH.ravel())
put('NACC', [len(ACC)])
for i, (lo, hi, s, perm) in enumerate(ACC):
    put('ACC%d' % i, np.r_[lo, hi, [s], perm])
put('X0', nf3.x0)
put('J', nf3.J)
put('HK', nf3.Hk)
put('MUS', nf3.MUS)
put('HS', nf3.HS)
put('KK', nf3._kk())
for k in range(14):
    put('S%d' % k, nf3.S[k])
put('KH_SUP', [nf3.KH_SUP]); put('PAD', [nf3.PAD]); put('KCUBE', [nf3.KCUBE]); put('RADMAX', [nf3.RADMAX])
put('NFR', [HB.NFR])
open(out, 'w').write('\n'.join(lines) + '\n')
print('wrote', out, len(lines), 'sections; acceptance boxes', len(ACC))

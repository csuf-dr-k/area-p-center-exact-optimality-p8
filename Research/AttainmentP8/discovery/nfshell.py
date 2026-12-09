"""Discovery tool (NOT part of any proof; float prototype): near-field shell test in the MS frame.
Root cube x0 +- a; accept the robust cube x0 +- ha; exclude a box by (1) the pointwise KKT radial
leaf (nf3.kkt_radial) or (2) the linear moving-witness Lagrangian leaf (lagbb8.leaf_bound, LP
multipliers).  Splits: acceptance faces first, else widest coordinate (or one-step lookahead).

usage: python3 -I -u nfshell.py <a> <ha> <maxnodes> <tlim_sec> [wide|look]
"""
import sys, os, time
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nf3
LB = nf3.LB


def test(lo, hi):
    if nf3.kkt_radial(lo, hi):
        return 'K'
    b, _ = LB.leaf_bound((lo + hi) / 2, (hi - lo) / 2)
    if b > LB.T:
        return 'L'
    return None


def main():
    a, ha, mx, tl = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
    mode = sys.argv[5] if len(sys.argv) > 5 else 'wide'
    x0 = nf3.x0; alo = x0 - ha; ahi = x0 + ha
    st = {'nodes': 0, 'A': 0, 'K': 0, 'L': 0}; stack = [(x0 - a, x0 + a)]; lv0 = 16 * np.log(2 * a); done = 0.0; t0 = time.time()
    while stack:
        lo, hi = stack.pop(); st['nodes'] += 1
        if st['nodes'] > mx or time.time() - t0 > tl:
            st['ABORT'] = 1; st['open'] = len(stack) + 1; break
        frac = np.exp(np.log(hi - lo).sum() - lv0)
        if np.all(lo >= alo) and np.all(hi <= ahi):
            st['A'] += 1; done += frac; continue
        r = test(lo, hi)
        if r:
            st[r] += 1; done += frac; continue
        cand = [(hi[i] - lo[i], i, v) for i in range(16) for v in (alo[i], ahi[i]) if lo[i] < v < hi[i]]
        if cand and np.all(hi > alo) and np.all(lo < ahi):
            _, q, mid = max(cand)
        elif mode == 'look':
            w = hi - lo; best = None
            for qq in np.argsort(-w)[:6]:
                m_ = (lo[qq] + hi[qq]) / 2; h1 = hi.copy(); h1[qq] = m_; l2 = lo.copy(); l2[qq] = m_
                sc = (test(lo, h1) is not None) + (test(l2, hi) is not None)
                if best is None or sc > best[0]:
                    best = (sc, qq, m_)
            q, mid = best[1], best[2]
        else:
            q = int(np.argmax(hi - lo)); mid = (lo[q] + hi[q]) / 2
        h1 = hi.copy(); h1[q] = mid; l2 = lo.copy(); l2[q] = mid
        stack.append((l2, hi)); stack.append((lo, h1))
        if st['nodes'] % 5000 == 0:
            print(st, 'resolved %.5f open %d t %d' % (done, len(stack), time.time() - t0)); sys.stdout.flush()
    st['resolved'] = done; st['sec'] = round(time.time() - t0, 1)
    print('FINAL a=%g ha=%g' % (a, ha), st)


main()

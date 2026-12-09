"""Float prototype (NOT rigorous; cost probe only): global exclusion branch-and-bound for the
lower bound rho_8(Q) >= L with the hybrid node test of the p = 6 localization engine:
(1) fixed witness exclusion, (2) single-coverer contraction, (3) Lagrangian linear-moving-
witness leaf (threshold L^2), (4) split (widest coordinate, or one-step lookahead).
Seven anchors label seven facilities.  The root is cut into a frontier of subboxes that are
solved in parallel; node counts are summed.

usage: python3 -I hybrid8.py L nproc frontier_depth nodecap_per_subtree [split: wide|look] [lag|nolag] [loc [nf] [ha=H] [tlim=SEC]]
"""
import sys, time
import numpy as np
from multiprocessing import Pool
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lagbb8 as LB

P = 8
ANCH = np.array([[0.2679, 0.0], [1.0, 0.7321], [0.0, 1.0], [0.9905, 0.0062],
                 [0.5359, 0.4641], [0.0, 0.4641], [0.5359, 1.0]])
GRID = np.array([(i / 20.0, j / 20.0) for i in range(21) for j in range(21)])
OFF = np.array([1e-5, 3e-5, 1e-4, 3e-4, 1e-3, 3e-3, 1e-2, 3e-2])
ANG = np.arange(16) * np.pi / 8
RING = (OFF[:, None, None] * np.stack([np.cos(ANG), np.sin(ANG)], 1)[None]).reshape(-1, 2)


ACC = []          # list of (lo, hi) labeled acceptance boxes (localization mode)
ANCHOR = False    # True: node test enforces |F_k - ANCH_k| <= L for k < 7 (exclusion 'N' + contraction); added 2026-12-01


def build_acceptance(L, ha):
    import itertools
    G0 = LB.MS.copy(); out = []
    for s in range(8):
        G = G0.copy()
        if s & 1: G = G[:, ::-1].copy()
        if s & 2: G[:, 0] = 1 - G[:, 0]
        if s & 4: G[:, 1] = 1 - G[:, 1]
        reach = [[m for m in range(P) if np.linalg.norm(G[m] - ANCH[k]) <= L + 0.004] for k in range(7)]
        for choice in itertools.product(*reach):
            if len(set(choice)) < 7:
                continue
            rest = [m for m in range(P) if m not in choice][0]
            lab = np.array([G[m] for m in choice] + [G[rest]]).ravel()
            if not any(np.abs(lab - (e[0] + e[1]) / 2).max() < 1e-9 for e in out):
                out.append((lab - ha, lab + ha, s, list(choice) + [rest]))
    return out


NF = None          # second-order near-field leaf module (loaded in localization mode with 'nf')
NFR = 0.05         # try the second-order leaf only within this sup-distance of an acceptance centre
NFMODE = 'nf'      # 'nf': per-box second-order leaf (nf2); 'nfr': pointwise KKT radial leaf (nf3)


def to_ms(lo, hi, s, perm):
    """map a labeled box to the MS frame (inverse of the symmetry used in build_acceptance)"""
    mlo = np.zeros(2 * P); mhi = np.zeros(2 * P)
    for k in range(P):
        xl, xh, yl, yh = lo[2 * k], hi[2 * k], lo[2 * k + 1], hi[2 * k + 1]
        if s & 4: yl, yh = 1 - yh, 1 - yl
        if s & 2: xl, xh = 1 - xh, 1 - xl
        if s & 1: xl, xh, yl, yh = yl, yh, xl, xh
        m = perm[k]; mlo[2 * m], mhi[2 * m], mlo[2 * m + 1], mhi[2 * m + 1] = xl, xh, yl, yh
    return mlo, mhi


def nf_leaf(lo, hi, L2):
    for a, b, s, perm in ACC:
        cen = (a + b) / 2
        if np.maximum(np.abs(lo - cen), np.abs(hi - cen)).max() <= NFR:
            mlo, mhi = to_ms(lo, hi, s, perm)
            if NFMODE == 'nfr':
                if NF.kkt_radial(mlo, mhi):
                    return True
                if NF.RADIAL_LP and NF.radial_lp(mlo, mhi):
                    return True
                continue
            bnd, _ = NF.leaf2((mlo + mhi) / 2, (mhi - mlo) / 2, T=L2)
            if bnd > L2:
                return True
    return False


def accepted(lo, hi):
    return any(np.all(lo >= e[0]) and np.all(hi <= e[1]) for e in ACC)


NFCUT = []        # extra half-widths of MS-centred cubes whose faces are used as cut planes (radial leaves)


def acc_cut(lo, hi):
    """a face of an overlapping acceptance box (or near-field cut cube) that cuts the box, or None"""
    best = None
    boxes = [(e[0], e[1]) for e in ACC]
    for e in ACC:
        cen = (e[0] + e[1]) / 2
        boxes += [(cen - r, cen + r) for r in NFCUT]
    for a, b in boxes:
        if np.all(hi > a) and np.all(lo < b):
            for i in range(2 * P):
                for v in (a[i], b[i]):
                    if lo[i] < v < hi[i] and (best is None or hi[i] - lo[i] > best[0]):
                        best = (hi[i] - lo[i], i, v)
    return best


def critpts(F):
    pts = [(0, 0), (1, 0), (0, 1), (1, 1)]
    for kind, S, bd in LB.CT[4:]:
        p = LB.vert(kind, S, bd, F)
        if p is not None and -1e-12 <= p[0] <= 1 + 1e-12 and -1e-12 <= p[1] <= 1 + 1e-12:
            pts.append(tuple(p))
    return np.array(pts)


def samples(lo, hi, L):
    F = ((lo + hi) / 2).reshape(P, 2)
    C = critpts(F)
    dmin = np.sqrt(((C[:, None, :] - F[None]) ** 2).sum(2)).min(1)
    C = C[dmin >= L - 0.03]
    S = [GRID]
    if len(C):
        S.append(C)
        S.append((C[:, None, :] + RING[None]).reshape(-1, 2))
    return np.clip(np.vstack(S), 0, 1)


def md2(S, lo, hi):
    """squared distance from each sample to each facility box: (n, P)"""
    x0, x1, y0, y1 = lo[0::2], hi[0::2], lo[1::2], hi[1::2]
    dx = np.maximum(0, np.maximum(x0[None] - S[:, :1], S[:, :1] - x1[None]))
    dy = np.maximum(0, np.maximum(y0[None] - S[:, 1:], S[:, 1:] - y1[None]))
    return dx * dx + dy * dy


def node_test(lo, hi, L, L2, uselag):
    """returns ('X', lo, hi) excluded, or ('S', lo, hi) needs split (possibly contracted)"""
    lo = lo.copy(); hi = hi.copy()
    for rnd in range(12):
        changed = False
        if ANCHOR:      # labeling: facility k (k < 7) covers anchor k (anchors pairwise > 2L apart; WLOG by permutation)
            for k in range(7):
                ax, ay = ANCH[k]; x0, x1, y0, y1 = lo[2 * k], hi[2 * k], lo[2 * k + 1], hi[2 * k + 1]
                dxm = max(0.0, x0 - ax, ax - x1); dym = max(0.0, y0 - ay, ay - y1)
                if dxm * dxm + dym * dym > L2:
                    return 'X', lo, hi, 'N'
                rx = np.sqrt(max(0.0, L2 - dym * dym)); ry = np.sqrt(max(0.0, L2 - dxm * dxm))
                nb = [max(x0, ax - rx), min(x1, ax + rx), max(y0, ay - ry), min(y1, ay + ry)]
                old = [x0, x1, y0, y1]; wx, wy = x1 - x0, y1 - y0
                for j in range(4):
                    if abs(nb[j] - old[j]) >= max(1e-7, 0.02 * (wx if j < 2 else wy)):
                        changed = True
                        if j == 0: lo[2 * k] = nb[0]
                        if j == 1: hi[2 * k] = nb[1]
                        if j == 2: lo[2 * k + 1] = nb[2]
                        if j == 3: hi[2 * k + 1] = nb[3]
        S = samples(lo, hi, L)
        D = md2(S, lo, hi)
        cov = D <= L2
        if (~cov.any(1)).any():
            return 'X', lo, hi, 'W'
        single = cov.sum(1) == 1
        if single.any():
            Ss = S[single]; Ds = D[single]; f = cov[single].argmax(1)
            for fac in np.unique(f):
                m = f == fac
                pts = Ss[m]
                x0, x1, y0, y1 = lo[2 * fac], hi[2 * fac], lo[2 * fac + 1], hi[2 * fac + 1]
                dym = np.maximum(0, np.maximum(y0 - pts[:, 1], pts[:, 1] - y1))
                dxm = np.maximum(0, np.maximum(x0 - pts[:, 0], pts[:, 0] - x1))
                rx = np.sqrt(np.maximum(0, L2 - dym ** 2)); ry = np.sqrt(np.maximum(0, L2 - dxm ** 2))
                nb = [max(x0, (pts[:, 0] - rx).max()), min(x1, (pts[:, 0] + rx).min()),
                      max(y0, (pts[:, 1] - ry).max()), min(y1, (pts[:, 1] + ry).min())]
                old = [x0, x1, y0, y1]
                wx, wy = x1 - x0, y1 - y0
                for k in range(4):
                    w = wx if k < 2 else wy
                    if abs(nb[k] - old[k]) >= max(1e-7, 0.02 * w):
                        changed = True
                        if k == 0: lo[2 * fac] = nb[0]
                        if k == 1: hi[2 * fac] = nb[1]
                        if k == 2: lo[2 * fac + 1] = nb[2]
                        if k == 3: hi[2 * fac + 1] = nb[3]
                if lo[2 * fac] > hi[2 * fac] or lo[2 * fac + 1] > hi[2 * fac + 1]:
                    return 'X', lo, hi, 'E'
        if not changed:
            break
    if uselag:
        LB.T = L2
        b, _ = LB.leaf_bound((lo + hi) / 2, (hi - lo) / 2)
        if b > L2:
            return 'X', lo, hi, 'G'
    if NF is not None and ACC and nf_leaf(lo, hi, L2):
        return 'X', lo, hi, 'Q'
    return 'S', lo, hi, None


def split_box(lo, hi, L, L2, mode, uselag):
    w = hi - lo
    cut = acc_cut(lo, hi) if ACC else None
    if cut is not None:
        q, m = cut[1], cut[2]
        h1 = hi.copy(); h1[q] = m; l2 = lo.copy(); l2[q] = m
        return (lo, h1), (l2, hi)
    if mode == 'look':
        best = None
        for q in np.argsort(-w)[:6]:
            m = (lo[q] + hi[q]) / 2
            h1 = hi.copy(); h1[q] = m; l2 = lo.copy(); l2[q] = m
            r1 = node_test(lo, h1, L, L2, uselag); r2 = node_test(l2, hi, L, L2, uselag)
            sc = (r1[0] == 'X') + (r2[0] == 'X')
            vol = np.log(np.maximum(r1[2] - r1[1], 1e-300)).sum() + np.log(np.maximum(r2[2] - r2[1], 1e-300)).sum()
            key = (sc, -vol)
            if best is None or key > best[0]:
                best = (key, q, m)
        q, m = best[1], best[2]
    else:
        q = int(np.argmax(w)); m = (lo[q] + hi[q]) / 2
    h1 = hi.copy(); h1[q] = m; l2 = lo.copy(); l2[q] = m
    return (lo, h1), (l2, hi)


def solve(args):
    lo, hi, L, cap, mode, uselag, acc, usenf, tlim, extra = args
    global ACC, NF, NFMODE, NFCUT
    ACC = acc; NFCUT = extra['nfcut']
    if usenf and NF is None:
        if usenf == 'nfr':
            import nf3 as _nf
        else:
            import nf2 as _nf
        NF = _nf; NFMODE = usenf
        if usenf == 'nfr': NF.RADIAL_LP = extra['rlp']
    L2 = (L + 1e-9) ** 2
    st = {'nodes': 0, 'W': 0, 'E': 0, 'G': 0, 'Q': 0, 'N': 0, 'A': 0, 'capped': 0, 'resolved': 0.0}
    t0 = time.time()
    lv0 = np.log(hi - lo).sum()
    st['root_lo'] = lo.tolist(); st['root_hi'] = hi.tolist()
    stack = [(lo, hi)]
    while stack:
        lo, hi = stack.pop(); st['nodes'] += 1
        if st['nodes'] > cap or time.time() - t0 > tlim:
            st['capped'] = 1; st['open'] = len(stack) + 1; break
        frac = np.exp(np.log(np.maximum(hi - lo, 1e-300)).sum() - lv0)
        if ACC and accepted(lo, hi):
            st['A'] += 1; st['resolved'] += frac; continue
        r, lo2, hi2, why = node_test(lo, hi, L, L2, uselag)
        if r == 'X':
            st[why] += 1; st['resolved'] += frac; continue
        a, b = split_box(lo2, hi2, L, L2, mode, uselag)
        stack.append(b); stack.append(a)
    return st


SHELL = 0.0       # > 0: root = first labeled MS centre +- SHELL (near-field shell test)


def frontier(L, depth, uselag):
    L2 = (L + 1e-9) ** 2
    lo = np.zeros(2 * P); hi = np.ones(2 * P)
    for k in range(7 if SHELL <= 0 else 0):
        lo[2 * k] = max(0, ANCH[k, 0] - L); hi[2 * k] = min(1, ANCH[k, 0] + L)
        lo[2 * k + 1] = max(0, ANCH[k, 1] - L); hi[2 * k + 1] = min(1, ANCH[k, 1] + L)
    if SHELL > 0:
        cen = (ACC[0][0] + ACC[0][1]) / 2; lo = cen - SHELL; hi = cen + SHELL
    level = [(lo, hi)]; pre = 0
    for dlev in range(depth):
        nxt = []
        for lo, hi in level:
            pre += 1
            if ACC and accepted(lo, hi):
                continue
            r, lo2, hi2, why = node_test(lo, hi, L, L2, uselag)
            if r == 'X':
                continue
            a, b = split_box(lo2, hi2, L, L2, 'wide', uselag)
            nxt += [a, b]
        level = nxt
    return level, pre


if __name__ == '__main__':
    L = float(sys.argv[1]); npr = int(sys.argv[2]); depth = int(sys.argv[3]); cap = int(sys.argv[4])
    mode = sys.argv[5] if len(sys.argv) > 5 else 'wide'
    uselag = not (len(sys.argv) > 6 and sys.argv[6] == 'nolag')
    usenf = False; tlim = 1e18; ha = 0.0025; RLP = False
    for arg in sys.argv[8:]:
        if arg in ('nf', 'nfr'): usenf = arg
        elif arg.startswith('ha='): ha = float(arg[3:])
        elif arg.startswith('tlim='): tlim = float(arg[5:])
        elif arg.startswith('shell='): SHELL = float(arg[6:])
        elif arg.startswith('nfcut='): NFCUT = [float(v) for v in arg[6:].split(',')]
        elif arg == 'rlp': RLP = True
    if len(sys.argv) > 7 and sys.argv[7] == 'loc':     # localization mode at threshold L
        ACC = build_acceptance(L, ha)
        print('localization mode: %d labeled acceptance boxes (half-width %g), second-order leaf %s' % (len(ACC), ha, usenf))
        if usenf == 'nf':
            import nf2; NF = nf2
        elif usenf == 'nfr':
            import nf3; NF = nf3; NFMODE = 'nfr'; nf3.RADIAL_LP = RLP
    t0 = time.time()
    level, pre = frontier(L, depth, uselag)
    print('L=%.5f frontier %d boxes after %d pre-nodes (lag=%s, split=%s)' % (L, len(level), pre, uselag, mode))
    sys.stdout.flush()
    with Pool(npr) as pool:
        res = []
        jobs = [(lo, hi, L, cap, mode, uselag, ACC, usenf, tlim, {'nfcut': NFCUT, 'rlp': RLP}) for lo, hi in level]
        for r_ in pool.imap_unordered(solve, jobs, chunksize=1):
            res.append(r_)
            print('SUBTREE %d/%d nodes %d capped %d open %d' % (len(res), len(jobs), r_['nodes'], r_.get('capped', 0), r_.get('open', 0)))
            sys.stdout.flush()
    tot = {k: sum(r.get(k, 0) for r in res) for k in ['nodes', 'W', 'E', 'G', 'Q', 'A', 'capped', 'open']}
    tot['subtrees_capped_resolved_min'] = min([r['resolved'] for r in res if r.get('capped')] or [1.0])
    tot['subtrees'] = len(res)
    tot['resolved_volume_fraction_mean'] = float(np.mean([r['resolved'] for r in res]))
    import json as _j
    _j.dump([{k: (float(v) if isinstance(v, (int, float, np.floating)) else v) for k, v in r.items()} for r in res],
            open('probe_data/hybrid_subtrees_%s_ha%s_%s%s.json' % (sys.argv[1], ha, usenf if usenf else 'lin', ('_shell%g' % SHELL) if SHELL > 0 else ''), 'w'))
    tot['nodes'] += pre
    print('L=%.5f TOTAL' % L, tot, 'wall %.0fs' % (time.time() - t0))

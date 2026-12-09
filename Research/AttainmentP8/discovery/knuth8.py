"""Discovery tool (NOT part of any proof; float prototype): Knuth random-path estimate of the size of
the localization branch-and-bound tree (hybrid8 node test, localization mode at threshold L).
Each sample descends from the root choosing a child uniformly at random until a leaf; for binary
splits the unbiased node-count estimate of that path is 2^(d+1) - 1.  Reports mean, median, quantiles.

usage: python3 -I -u knuth8.py <L> <nsamples> <nproc> <mode: hyb|shell> [nf|nfr|none] [ha=H] [a=A (shell)] [seed=S]
"""
import sys, os, time, json
import numpy as np
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hybrid8 as HB
ARGS = {}


def setup():
    nfm = ARGS['nf']
    HB.ACC = [] if ARGS.get('noacc') else HB.build_acceptance(ARGS['L'], ARGS['ha'])
    if nfm == 'nfr':
        import nf3; HB.NF = nf3; HB.NFMODE = 'nfr'
        if 'kh' in ARGS: nf3.KH_SUP = ARGS['kh']
        nf3.RADIAL_LP = bool(ARGS.get('rlp'))
        HB.NFCUT = ARGS.get('nfcut', [])
    elif nfm == 'nf':
        import nf2; HB.NF = nf2; HB.NFMODE = 'nf'


def root():
    L = ARGS['L']; P = HB.P
    if ARGS['mode'] == 'shell':          # labeled MS-centred cube (first acceptance entry)
        a, b, s, perm = HB.ACC[0]; c = (a + b) / 2
        return c - ARGS['a'], c + ARGS['a']
    lo = np.zeros(2 * P); hi = np.ones(2 * P)
    for k in range(7):
        lo[2 * k] = max(0, HB.ANCH[k, 0] - L); hi[2 * k] = min(1, HB.ANCH[k, 0] + L)
        lo[2 * k + 1] = max(0, HB.ANCH[k, 1] - L); hi[2 * k + 1] = min(1, HB.ANCH[k, 1] + L)
    return lo, hi


def path(seed):
    setup()
    rng = np.random.default_rng(seed)
    L = ARGS['L']; L2 = (L + 1e-9) ** 2
    lo, hi = root(); d = 0; why = None; t0 = time.time(); W = 1.0; tot = 1.0
    cens = [(e[0] + e[1]) / 2 for e in HB.ACC]
    def bdist(a_, b_):
        return min(np.maximum(0, np.maximum(a_ - c_, c_ - b_)).max() for c_ in cens) if cens else 0.0
    q = ARGS['bias']
    while True:
        if HB.ACC and HB.accepted(lo, hi):
            why = 'A'; break
        r, lo2, hi2, w = HB.node_test(lo, hi, L, L2, True)
        if r == 'X':
            why = w; break
        if d >= 400:
            why = 'DEPTH'; break
        (a1, b1), (a2, b2) = HB.split_box(lo2, hi2, L, L2, ARGS['split'], True)
        d1, d2 = bdist(a1, b1), bdist(a2, b2)
        p1 = 0.5 if d1 == d2 else (q if d1 < d2 else 1 - q)
        if rng.random() < p1:
            lo, hi = a1, b1; W /= p1
        else:
            lo, hi = a2, b2; W /= (1 - p1)
        tot += W
        d += 1
    c = (lo + hi) / 2
    dist = min(np.abs(c - (e[0] + e[1]) / 2).max() for e in HB.ACC) if HB.ACC else -1
    return d, why, float(dist), time.time() - t0, tot, c.tolist()


if __name__ == '__main__':
    ARGS['L'] = float(sys.argv[1]); n = int(sys.argv[2]); npr = int(sys.argv[3]); ARGS['mode'] = sys.argv[4]
    ARGS['nf'] = sys.argv[5] if len(sys.argv) > 5 else 'none'; ARGS['ha'] = 0.0025; ARGS['a'] = 0.02; seed0 = 0
    ARGS['split'] = 'look'; ARGS['bias'] = 0.5
    for x in sys.argv[6:]:
        if x.startswith('ha='): ARGS['ha'] = float(x[3:])
        if x.startswith('a='): ARGS['a'] = float(x[2:])
        if x.startswith('seed='): seed0 = int(x[5:])
        if x.startswith('split='): ARGS['split'] = x[6:]
        if x.startswith('bias='): ARGS['bias'] = float(x[5:])
        if x == 'noacc': ARGS['noacc'] = True
        if x.startswith('kh='): ARGS['kh'] = float(x[3:])
        if x == 'rlp': ARGS['rlp'] = True
        if x.startswith('nfcut='): ARGS['nfcut'] = [float(v) for v in x[6:].split(',')]
    t0 = time.time()
    with Pool(npr) as pool:
        res = pool.map(path, range(seed0, seed0 + n), chunksize=1)
    d = np.array([r[0] for r in res]); est = np.array([r[4] for r in res])
    whys = {}
    for r in res:
        whys[r[1]] = whys.get(r[1], 0) + 1
    print('ARGS', ARGS)
    print('paths %d  depth: min %d median %d max %d   leaf types %s' % (n, d.min(), np.median(d), d.max(), whys))
    se = est.std(ddof=1) / np.sqrt(len(est))
    print('Knuth estimate of tree size: mean %.3e +- %.1e (s.e.)  median path estimate %.3e  max %.3e' % (est.mean(), se, np.median(est), est.max()))
    deep = sorted(res, key=lambda r: -r[0])[:10]
    print('deepest paths (depth, leaf, sup-dist of final box centre to nearest MS acceptance centre):', [(r[0], r[1], round(r[2], 4)) for r in deep])
    print('wall %.0fs' % (time.time() - t0))
    json.dump({'args': ARGS, 'paths': res}, open('probe_data/knuth_%s_%s_ha%s_a%s_%s_b%s_kh%s%s.json' % (ARGS['mode'], ARGS['nf'], ARGS['ha'], ARGS['a'], ARGS['split'], ARGS['bias'], ARGS.get('kh', 'def'), ('_noacc' if ARGS.get('noacc') else '') + ('_rlp' if ARGS.get('rlp') else '') + ('_cut' if ARGS.get('nfcut') else '')), 'w'))

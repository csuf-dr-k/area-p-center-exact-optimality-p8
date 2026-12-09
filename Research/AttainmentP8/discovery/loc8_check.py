"""Discovery tool (NOT part of any proof): cross-check of the C++ port loc8.cpp against the Python
localization engine (hybrid8 + lagbb8 + nf3, settings 'loc nfr rlp nfcut=0.02', threshold R_MS).
np.argsort is patched to a STABLE sort, so that the Python lookahead split breaks width ties exactly
as the C++ port does (std::stable_sort, descending).

usage:
  python3 -I -u loc8_check.py nodes <nsub> <maxnodes> <nproc>   # record Python node tests, compare per box
  python3 -I -u loc8_check.py trees <nsub> <maxnodes> <nproc>   # compare whole subtree node counts
Subtrees are taken from the 2026-11-30 time-limited run (hybrid_subtrees_..._nfr.json) with at most
<maxnodes> nodes there, plus (nodes mode) a capped near-field shell subtree around an MS image.
"""
import sys, os, json, subprocess, time
import numpy as np
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
_orig_argsort = np.argsort


def _stable_argsort(a, *args, **kw):
    kw.setdefault('kind', 'stable')
    return _orig_argsort(a, *args, **kw)


np.argsort = _stable_argsort
import hybrid8 as HB
import nf3

L = HB.LB.R
CONSTS = os.path.join(HERE, 'probe_data', 'loc8_consts.txt')


ANCH_ON = 'anch' in sys.argv
EXTRA = ['anch'] if ANCH_ON else []


def setup():
    HB.ACC = HB.build_acceptance(L, 0.0025); HB.NF = nf3; HB.NFMODE = 'nfr'; nf3.RADIAL_LP = True; HB.NFCUT = [0.02]
    HB.ANCHOR = ANCH_ON


REC = []
_node_test = HB.node_test


def rec_node_test(lo, hi, L_, L2, uselag):
    r = _node_test(lo, hi, L_, L2, uselag)
    HB.LB.T = L2
    lb, _ = HB.LB.leaf_bound((lo + hi) / 2, (hi - lo) / 2)
    kr = rl = -1
    for a, b, s, perm in HB.ACC:
        cen = (a + b) / 2
        if np.maximum(np.abs(lo - cen), np.abs(hi - cen)).max() <= HB.NFR:
            mlo, mhi = HB.to_ms(lo, hi, s, perm); kr = int(bool(nf3.kkt_radial(mlo, mhi))); rl = int(bool(nf3.radial_lp(mlo, mhi)))
            break
    REC.append((lo.copy(), hi.copy(), r[3] if r[0] == 'X' else 'S', float(lb), kr, rl, r[1].copy(), r[2].copy()))
    return r


def job(args):
    lo, hi, cap, record = args
    setup()
    if record:
        HB.node_test = rec_node_test
    REC.clear()
    st = HB.solve((np.array(lo), np.array(hi), L, cap, 'look', True, HB.ACC, False, 1e18, {'nfcut': [0.02], 'rlp': True}))
    return st, list(REC)


def roots(nsub, maxnodes):
    d = json.load(open(os.path.join(HERE, 'probe_data', 'hybrid_subtrees_0.2603001058865249_ha0.0025_nfr.json')))
    sel = [r for r in d if not r.get('capped') and 3 <= r['nodes'] <= maxnodes]
    rng = np.random.default_rng(1)
    idx = rng.choice(len(sel), size=min(nsub, len(sel)), replace=False)
    return [(sel[i]['root_lo'], sel[i]['root_hi']) for i in sorted(idx)]


if __name__ == '__main__':
    what = sys.argv[1]; nsub = int(sys.argv[2]); maxn = int(sys.argv[3]); npr = int(sys.argv[4])
    setup()
    R = roots(nsub, maxn) if what != 'radial' else []
    if what == 'radial':     # random near-field boxes (labeled frame of ACC[0]); compare radial leaves only
        rng = np.random.default_rng(7); a, b, s, perm = HB.ACC[0]; c = (a + b) / 2; boxes = []
        while len(boxes) < nsub:
            d = rng.uniform(-1, 1, 16); d *= rng.uniform(0.003, 0.03) / np.abs(d).max()
            hw = rng.uniform(0.0002, 0.004) * rng.uniform(0.2, 1.0, 16)
            boxes.append((c + d - hw, c + d + hw))
        py = []
        for lo, hi in boxes:
            mlo, mhi = HB.to_ms(lo, hi, s, perm)
            py.append((int(bool(nf3.kkt_radial(mlo, mhi))), int(bool(nf3.radial_lp(mlo, mhi)))))
        tmp = os.path.join(HERE, 'probe_data', 'loc8_check_boxes.txt')
        with open(tmp, 'w') as f:
            for lo, hi in boxes:
                f.write(' '.join('%.17g' % v for v in np.r_[lo, hi]) + '\n')
        res = subprocess.run([os.path.join(HERE, 'loc8'), 'check', CONSTS, tmp, 'nfcut=0.02'], capture_output=True, text=True, cwd=HERE)
        cc = [(int(l.split()[2]), int(l.split()[3])) for l in res.stdout.strip().split('\n')]
        from collections import Counter
        print('radial boxes %d: python (kkt,lp) %s ; c++ %s ; kkt mismatches %d ; lp mismatches %d' % (len(boxes), Counter(py), Counter(cc),
              sum(p[0] != q[0] for p, q in zip(py, cc)), sum(p[1] != q[1] for p, q in zip(py, cc))))
        sys.exit(0)
    if what == 'nodes':
        a, b, s, perm = HB.ACC[0]; c = (a + b) / 2
        jobs = [(lo, hi, 10 ** 9, True) for lo, hi in R] + [((c - 0.03).tolist(), (c + 0.03).tolist(), 40, True)]
    else:
        jobs = [(lo, hi, 10 ** 9, False) for lo, hi in R]
    t0 = time.time()
    with Pool(npr) as pool:
        out = pool.map(job, jobs, chunksize=1)
    print('python done %.0fs' % (time.time() - t0)); sys.stdout.flush()
    tmp = os.path.join(HERE, 'probe_data', 'loc8_check_boxes.txt')
    if what == 'nodes':
        recs = [r for st, rec in out for r in rec]
        with open(tmp, 'w') as f:
            for r in recs:
                f.write(' '.join('%.17g' % v for v in np.r_[r[0], r[1]]) + '\n')
        t1 = time.time()
        res = subprocess.run([os.path.join(HERE, 'loc8'), 'check', CONSTS, tmp, 'nfcut=0.02'] + EXTRA, capture_output=True, text=True, cwd=HERE)
        print('c++ check %.1fs for %d boxes' % (time.time() - t1, len(recs)))
        lines = res.stdout.strip().split('\n')
        assert len(lines) == len(recs), (len(lines), len(recs), res.stderr[:500])
        nwhy = nlb = nkr = nrl = nbox = 0; lbmax = 0.0; boxmax = 0.0; examples = []
        for r, ln in zip(recs, lines):
            t = ln.split(); why = t[0]; lb = float(t[1]); kr = int(t[2]); rl = int(t[3])
            v = np.array([float(x) for x in t[4:]]); clo, chi = v[:16], v[16:]
            if why != r[2]:
                nwhy += 1
                if len(examples) < 8: examples.append(('why', r[2], why, r[3], lb))
            dl = abs(lb - r[3]) if (lb > -1 or r[3] > -1) else 0.0
            lbmax = max(lbmax, dl)
            if dl > 1e-9:
                nlb += 1
                if len(examples) < 8: examples.append(('lb', r[3], lb, r[3] - lb, r[2], why))
            if kr != r[4]: nkr += 1
            if rl != r[5]:
                nrl += 1
                if len(examples) < 8: examples.append(('rl', r[5], rl))
            db = max(np.abs(clo - r[6]).max(), np.abs(chi - r[7]).max())
            boxmax = max(boxmax, db)
            if db > 1e-12: nbox += 1
        print('boxes compared %d: node-test outcome mismatches %d; leaf-bound |diff| max %.2e (>1e-9: %d); kkt_radial mismatches %d; '
              'radial_lp mismatches %d; contracted-box max diff %.2e (>1e-12: %d); near-field boxes %d' %
              (len(recs), nwhy, lbmax, nlb, nkr, nrl, boxmax, nbox, sum(1 for r in recs if r[4] >= 0)))
        from collections import Counter
        print('python outcomes', Counter(r[2] for r in recs), 'kkt_radial true', sum(r[4] == 1 for r in recs), 'radial_lp true', sum(r[5] == 1 for r in recs))
        print('examples', examples)
    else:
        with open(tmp, 'w') as f:
            for lo, hi in R:
                f.write(' '.join('%.17g' % v for v in np.r_[lo, hi]) + '\n')
        outf = os.path.join(HERE, 'probe_data', 'loc8_check_trees.jsonl')
        t1 = time.time()
        subprocess.run([os.path.join(HERE, 'loc8'), 'sub', CONSTS, tmp, str(npr), '0', '1e18', 'look', 'nfcut=0.02', 'out=' + outf] + EXTRA,
                       capture_output=True, text=True, cwd=HERE)
        print('c++ sub %.1fs' % (time.time() - t1))
        cc = {}
        for ln in open(outf):
            r = json.loads(ln); cc[r['i']] = r
        same = 0; rows = []
        for i, (st, _) in enumerate(out):
            c = cc[i]
            rows.append((int(st['nodes']), c['nodes'], {k: int(st.get(k, 0)) for k in 'WEGQNA'}, {k: c.get(k, 0) for k in 'WEGQNA'}))
            same += int(st['nodes']) == c['nodes']
        print('subtrees %d, identical node counts %d; python total %d, c++ total %d' % (len(out), same, sum(r[0] for r in rows), sum(r[1] for r in rows)))
        for r in rows:
            if r[0] != r[1]:
                print('  differs:', r)

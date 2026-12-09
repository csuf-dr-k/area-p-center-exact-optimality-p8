"""Discovery tool (NOT part of any proof): re-run chosen time-limited subtrees of a hybrid8 shell run
to completion (same node test: localization at R_MS, radial KKT + radial LP leaves, 0.02-cube cuts).

usage: python3 -I -u finish_subtrees.py <subtrees.json> <idx> [<idx> ...]
"""
import sys, os, json
import numpy as np
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hybrid8 as HB

L = HB.LB.R
ACC = HB.build_acceptance(L, 0.0025)
R = json.load(open(sys.argv[1]))


def run(i):
    r = R[i]
    st = HB.solve((np.array(r['root_lo']), np.array(r['root_hi']), L, 10 ** 8, 'look', True, ACC, 'nfr', 1e18,
                   {'nfcut': [0.02], 'rlp': True}))
    return i, {k: v for k, v in st.items() if k not in ('root_lo', 'root_hi')}


if __name__ == '__main__':
    idx = [int(x) for x in sys.argv[2:]]
    with Pool(len(idx)) as p:
        for i, st in p.imap_unordered(run, idx):
            print('subtree', i, st); sys.stdout.flush()

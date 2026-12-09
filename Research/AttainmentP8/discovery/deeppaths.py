"""Discovery tool (NOT part of any proof): replay chosen Knuth paths (knuth8.path, deterministic per
seed) and locate their final boxes: covering radius of the box centre, and nearest census
representative modulo the 8 symmetries of Q and relabeling (Hungarian matching).

usage: python3 -I -u deeppaths.py <L> <bias> <seed> [<seed> ...]
"""
import sys, os, json, itertools
import numpy as np
from scipy.optimize import linear_sum_assignment
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import knuth8 as K
from covrad import covering_radius

K.ARGS.update({'L': float(sys.argv[1]), 'mode': 'hyb', 'nf': 'nfr', 'ha': 0.0025, 'a': 0.02, 'split': 'look', 'bias': float(sys.argv[2])})
reps = json.load(open('probe_data/census_reps.json'))['reps']


def syms(F):
    for s in range(8):
        G = F.copy()
        if s & 1: G = G[:, ::-1].copy()
        if s & 2: G[:, 0] = 1 - G[:, 0]
        if s & 4: G[:, 1] = 1 - G[:, 1]
        yield G


def nearest(F):
    best = (9, None)
    for ri, r in enumerate(reps):
        Rf = np.array(r['F'])
        for G in syms(Rf):
            D = np.abs(F[:, None, :] - G[None]).max(2)
            a, b = linear_sum_assignment(D)
            v = D[a, b].max()
            if v < best[0]:
                best = (v, ri)
    return best


for sd in map(int, sys.argv[3:]):
    d, why, dist, t, tot, c = K.path(sd)
    F = np.array(c).reshape(8, 2)
    cr = covering_radius(F)
    v, ri = nearest(F)
    print('seed %d depth %d leaf %s  covrad(centre)-R_MS = %+.3e  nearest census rep #%d (val-R_MS %+.3e, count %d) sup-dist %.4f'
          % (sd, d, why, cr - K.ARGS['L'], ri, reps[ri]['val'] - K.ARGS['L'], reps[ri]['count'], v))

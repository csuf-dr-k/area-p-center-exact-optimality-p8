"""Discovery tool (NOT part of any proof; untrusted float numerics): largest sup-cube around MS on
which the third-order Taylor bound for the fixed-multiplier Lagrangian phi certifies phi > R^2
outside a negligible core:  need  3 / sup_{cube} K_H  >=  max_{cube} |d|_H = cubeH * a.
Also reports the Frobenius norm of the H-normalized third-derivative tensor (an easily certifiable
upper bound for K_H) and witness legitimacy margins on the cube.

usage: python3 -I -u nearfield8b.py [out.json]
"""
import sys, os, json
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nf2
from nearfield8 import KH, LiT, H0, x0, cubeH, R   # noqa (re-runs the x0 analysis prints)

rng = np.random.default_rng(11)


def frobH(T3):
    Tv = np.einsum('ijk,ia,jb,kc->abc', T3, LiT, LiT, LiT)
    return np.sqrt((Tv ** 2).sum())


def witness(x):
    F = x.reshape(8, 2); wm = np.inf; sl = np.inf
    for k, ((tp, fac), idx) in enumerate(zip(nf2.CON, nf2.IDX)):
        g, _, _, vv = nf2.con_eval(k, x[idx])
        for q in range(8):
            if q not in fac:
                wm = min(wm, ((vv - F[q]) ** 2).sum() - g)
        sl = min(sl, vv.min(), 1 - vv.max()) if tp == 'C' else min(sl, (vv[1] if tp in 'LR' else vv[0]), 1 - (vv[1] if tp in 'LR' else vv[0]))
    return wm, sl


res = {}
for a in [0.005, 0.01, 0.02, 0.03, 0.04, 0.05]:
    pts = [x0 + rng.uniform(-a, a, 16) for _ in range(30)] + [x0 + a * rng.choice([-1, 1], 16) for _ in range(30)]
    Ks = []; Fs = []; W = []; S = []; phimin = np.inf
    for x in pts:
        T3 = nf2.phi_third(x)
        Ks.append(KH(T3, starts=8)[0]); Fs.append(frobH(T3))
        w_, s_ = witness(x); W.append(w_); S.append(s_)
        phimin = min(phimin, nf2.phi_derivs(x)[0] - R * R)
    supK = max(Ks); ok = 3 / supK >= cubeH * a
    res[a] = {'supK_H': supK, 'supFrobH': max(Fs), 'need_K_le': 3 / (cubeH * a), 'taylor_ok': bool(ok),
              'frob_ok': bool(3 / max(Fs) >= cubeH * a), 'witness_min': min(W), 'vertex_slack_min': min(S),
              'phi_minus_R2_min_sampled': phimin}
    print('a=%.3f  sup K_H=%.2f  sup |T|_F(H)=%.2f  need K <= %.2f  taylor_ok=%s frob_ok=%s  witness margin min %.4f  vertex slack %.4f  min(phi-R^2) %.2e'
          % (a, supK, max(Fs), 3 / (cubeH * a), ok, res[a]['frob_ok'], min(W), min(S), phimin))
if len(sys.argv) > 1:
    json.dump(res, open(sys.argv[1], 'w'), indent=1)

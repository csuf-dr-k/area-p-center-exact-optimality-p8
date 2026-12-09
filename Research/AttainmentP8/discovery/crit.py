import sys, numpy as np
sys.path.insert(0, sys.argv[1])
from covrad import candidates, sym_config
x = [0.20860343034638332, 0.15569436635788533, 0.17939330281386331, 0.24678218828376594]
F = sym_config(*x)
names = ['A00','A10','A01','A11','Lft','Rgt','Bot','Top']
S = candidates(F)
D = np.sqrt(((S[:, None, :] - F[None, :, :]) ** 2).sum(-1))
m = D.min(1)
R = m.max()
print('R', repr(R))
crit = np.unique(np.round(S[m > R - 1e-6], 9), axis=0)
for s in crit:
    d = np.sqrt(((F - s) ** 2).sum(1))
    inc = [names[i] for i in range(8) if abs(d[i] - R) < 1e-6]
    print(np.round(s, 6), round(np.min(d), 9), inc)

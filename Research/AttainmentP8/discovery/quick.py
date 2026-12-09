import sys, time, numpy as np
sys.path.insert(0, sys.argv[1])
from covrad import covering_radius, sym_config
t=time.time()
for _ in range(100): covering_radius(sym_config(0.2,0.15,0.18,0.25))
print('per call', (time.time()-t)/100)
print(covering_radius(sym_config(0.2,0.15,0.18,0.25), True))

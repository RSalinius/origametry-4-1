import numpy as np, itertools, sys
d = np.loadtxt('../data/al6ab5a7b_degphi_fiber_seed1.txt')
Z = d[:,0::2] + 1j*d[:,1::2]
print(Z.shape)
nm = np.linalg.norm(Z, axis=1)
print('norm quantiles', np.quantile(nm,[0,.1,.5,.9,1]))
names='c s x0 y0 al be ga p q'.split()
print('per-coordinate abs max', np.abs(Z).max(0).round(2))
# sign symmetries
cnt = {}
for eps in itertools.product([1,-1], repeat=9):
    e = np.array(eps)
    if all(e==1): continue
    W = Z*e
    # fraction of W found in Z
    D = np.linalg.norm(W[:,None,:]-Z[None,:,:],axis=2).min(1)
    f = (D < 1e-6*(1+nm)).mean()
    if f > 0.05: print(eps, f)

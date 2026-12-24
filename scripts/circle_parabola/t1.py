import sys,time; sys.path.insert(0,'scripts/circle_parabola')
from mono import *
names,ctx,R,facs=resultant_fl('5a10a')
R=[f for f,e in facs if f.degrees()[1]==8][0]
S=Sys(R,names)
rng=np.random.default_rng(1)
th0=rng.integers(-5,6,size=S.n).astype(complex)
t=time.time()
for _ in range(20): S.VJ(th0)
print('VJ time',(time.time()-t)/20, S.nt)
c0=S.cvec(th0); print(c0)
c1=c0+(np.abs(c0)+1)*(rng.normal(size=8)+1j*rng.normal(size=8))*0.7
t=time.time(); x=S.track(th0,c0,c1); print(x, time.time()-t)

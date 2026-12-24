import sys,json; sys.path.insert(0,'scripts/circle_parabola')
from mono import *
name=sys.argv[1]; seed=int(sys.argv[2]); fix=json.loads(sys.argv[3]) if len(sys.argv)>3 else {}
names,ctx,R,facs=resultant_fl(name,fix)
R=[f for f,e in facs if f.degrees()[1]==8][0]
S=Sys(R,names)
rng=np.random.default_rng(seed)
th0=(rng.integers(1,7,size=S.n)*rng.choice([-1,1],size=S.n)).astype(complex)+0j
print(names,th0,flush=True)
c=S.cvec(th0); print('c0',c)
sols,perms,c0=monodromy(S,th0,rng)
print('N=',len(sols))
json.dump({'name':name,'seed':seed,'N':len(sols),'th0':[[z.real,z.imag] for z in th0],'perms':perms},open(f'scripts/data/circle_parabola_invert_mono_{name}_{seed}.json','w'))

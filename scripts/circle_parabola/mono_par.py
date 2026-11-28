"""Monodromia numerica paralela. uso: mono_par.py axioma seed [fix_json] [tlimit_s] [nproc]"""
import sys, json, time, numpy as np, multiprocessing as mp_
sys.path.insert(0,'scripts/circle_parabola')
from mono import *
G={}
def init(name,fix):
    names,ctx,R,facs=resultant_fl(name,fix)
    R=[f for f,e in facs if f.degrees()[1]==8][0]
    G['S']=Sys(R,names)
def work(a):
    x,c0,c1,c2=a
    S=G['S']
    for p,q in ((c0,c1),(c1,c2),(c2,c0)):
        x=S.track(x,p,q)
        if x is None: return None
    return x
if __name__=="__main__":
    name=sys.argv[1]; seed=int(sys.argv[2]); fix=json.loads(sys.argv[3]) if len(sys.argv)>3 else {}
    tl=float(sys.argv[4]) if len(sys.argv)>4 else 480; npr=int(sys.argv[5]) if len(sys.argv)>5 else 8
    init(name,fix); S=G['S']
    rng=np.random.default_rng(seed)
    th0=(rng.integers(1,7,size=S.n)*rng.choice([-1,1],size=S.n)).astype(complex)
    c0=S.cvec(th0); print('th0',th0.real,flush=True)
    sols=[th0]; perms=[]; since=0; t0=time.time()
    def find(x):
        for i,s in enumerate(sols):
            if np.linalg.norm(s-x)<1e-6*(1+np.linalg.norm(s)): return i
        return -1
    with mp_.Pool(npr,initializer=init,initargs=(name,fix)) as pool:
        for loop in range(1000):
            sc=np.abs(c0)+1
            c1=c0+sc*(rng.normal(size=8)+1j*rng.normal(size=8))*0.7
            c2=c0+sc*(rng.normal(size=8)+1j*rng.normal(size=8))*0.7
            res=pool.map(work,[(x,c0,c1,c2) for x in sols],chunksize=2)
            new=0; perm=[]
            for x in res:
                if x is None: perm.append(-1); continue
                j=find(x)
                if j<0: sols.append(x); j=len(sols)-1; new+=1
                perm.append(j)
            perms.append(perm); since=0 if new else since+1
            print(f"loop {loop} N={len(sols)} new={new} fail={perm.count(-1)} t={time.time()-t0:.0f}s",flush=True)
            if since>=int(sys.argv[6] if len(sys.argv)>6 else 8) or time.time()-t0>tl: break
    json.dump({'name':name,'seed':seed,'fix':fix,'N':len(sols),'sols':[[[z.real,z.imag] for z in s] for s in sols],'c0':[[z.real,z.imag] for z in c0],'perms':perms},open(f'scripts/data/circle_parabola_invert_mono_{name}_{seed}.json','w'))
    print('N=',len(sols))

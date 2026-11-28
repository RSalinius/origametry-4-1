"""Monodromia numerica paralela para un corte de 7bb. uso: slices_mono.py <slug> seed [tlimit] [nproc] [maxN]
slug = nombre del pkl (scripts/data/circle_parabola_7bb_slices_R_<slug>.pkl)"""
import sys, json, time, pickle, numpy as np, multiprocessing as mp_
sys.path.insert(0,'scripts/circle_parabola')
from mono import Sys
G={}
class FR:
    def __init__(s,d): s.d=d
    def to_dict(s): return s.d
def init(slug):
    names,D,d=pickle.load(open(f'scripts/data/circle_parabola_7bb_slices_R_{slug}.pkl','rb'))
    G['S']=Sys(FR(D),names,d); G['names']=names
def work(a):
    x,c0,c1,c2=a; S=G['S']
    for p,q in ((c0,c1),(c1,c2),(c2,c0)):
        x=S.track(x,p,q)
        if x is None: return None
    # refinar en c0 y comprobar residuo relativo
    for _ in range(3):
        F,JF,V=S.F(x,c0)
        try: x=x-np.linalg.solve(JF,F)
        except np.linalg.LinAlgError: return None
    F,JF,V=S.F(x,c0)
    if np.linalg.norm(F)/(np.linalg.norm(V)+1e-300)>1e-8: return None
    return x
if __name__=="__main__":
    slug=sys.argv[1]; seed=int(sys.argv[2]); tl=float(sys.argv[3]) if len(sys.argv)>3 else 360
    npr=int(sys.argv[4]) if len(sys.argv)>4 else 8; maxN=int(sys.argv[5]) if len(sys.argv)>5 else 80
    init(slug); S=G['S']; d=S.d
    rng=np.random.default_rng(seed)
    while True:
        th0=(rng.integers(1,9,size=S.n)*rng.choice([-1,1],size=S.n)).astype(complex)
        c0=S.cvec(th0); sv=np.linalg.svd(S.F(th0,c0)[1])[1]
        if sv[-1]/sv[0]>1e-9: break
    sols=[th0]; since=0; t0=time.time(); fails=[]; hist=[]
    def find(x):
        for i,s in enumerate(sols):
            if np.linalg.norm(s-x)<1e-6*(1+np.linalg.norm(s)): return i
        return -1
    status='?'
    with mp_.Pool(npr,initializer=init,initargs=(slug,)) as pool:
        for loop in range(2000):
            sc=np.abs(c0)+1
            c1=c0+sc*(rng.normal(size=d)+1j*rng.normal(size=d))*0.7
            c2=c0+sc*(rng.normal(size=d)+1j*rng.normal(size=d))*0.7
            res=pool.map(work,[(x,c0,c1,c2) for x in sols],chunksize=1)
            new=0; nf=0
            for x in res:
                if x is None: nf+=1; continue
                if find(x)<0: sols.append(x); new+=1
            fr=nf/len(res); fails.append(fr); hist.append(len(sols))
            since=0 if new else since+1
            print(f"loop {loop} N={len(sols)} new={new} fail={nf}/{len(res)} t={time.time()-t0:.0f}s",flush=True)
            if since>=6 and fr<0.10: status='saturado'; break
            if len(sols)>=maxN: status=f'tope N>={maxN}'; break
            if time.time()-t0>tl: status='tiempo'; break
    mx=max(np.abs(s).max() for s in sols)
    out={'slug':slug,'seed':seed,'N':len(sols),'status':status,'loops':len(fails),'fail_frac_last6':float(np.mean(fails[-6:])),'fail_frac_all':float(np.mean(fails)),'max_abs_theta':float(mx),'hist':hist}
    json.dump(out,open(f'scripts/data/circle_parabola_7bb_slices_mono_{slug}_{seed}.json','w'))
    print(json.dumps(out))

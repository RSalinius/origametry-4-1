import sys, time, random, json
sys.path.insert(0, "scripts/circle_parabola")
from cp_model import *
import sympy as sp

def maxfac(e1,e2,elim,keep):
    t=time.time()
    res = sp.resultant(sp.Poly(e1,elim), sp.Poly(e2,elim)).as_expr() if False else sp.resultant(e1,e2,elim)
    _,facs = sp.factor_list(res, keep)
    ds=sorted([(sp.Poly(f,keep).degree(),mm) for f,mm in facs])
    best=max((f for f,_ in facs), key=lambda f: sp.Poly(f,keep).degree())
    return best, ds, time.time()-t

if __name__=="__main__":
    name=sys.argv[1]; seed=int(sys.argv[2]) if len(sys.argv)>2 else 1
    rng=random.Random(seed)
    vals=[rnd(rng) for _ in range(NPAR[name])]
    e1,e2=build(name,vals)
    print(name,"vals",vals)
    for elim,keep in ((u,m),(m,u)):
        b,ds,tt=maxfac(e1,e2,elim,keep)
        print(" keep",keep,"factor degrees (deg,mult):",ds,"time %.1fs"%tt, flush=True)

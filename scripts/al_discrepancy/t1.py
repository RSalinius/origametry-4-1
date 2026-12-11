import sys,random,time; sys.path.insert(0,"scripts/al_discrepancy")
from lib import *
def run(name,param,seed,vars_=(W,)):
    rng=random.Random(seed)
    eqs=build(name,param,rng)
    G=sp.groebner(eqs,X,Y,Z,W,order="grevlex")
    if not G.is_zero_dimensional: return "pos-dim"
    out=[]
    for v in vars_:
        gens=[g for g in (X,Y,Z,W) if g!=v]+[v]
        H=sp.groebner(eqs,*gens,order="lex") if v!=W else G.fglm("lex")
        f0=H.exprs[-1]
        out.append((str(v),sp.Poly(f0,v).degree(), sorted((sp.Poly(f,v).degree(),m) for f,m in sp.factor_list(f0)[1])))
    return out
if __name__=="__main__":
    names=sys.argv[1].split(","); 
    for name in names:
        for pn in ["slope","xslope","gen1","gen2"]:
            for seed in [1,2]:
                if pn.startswith("gen"):
                    r=random.Random(100+int(pn[3:])); T=tuple(tuple(r.randint(-3,3) for _ in range(3)) for _ in range(3))
                    param=T
                else: param=pn
                t=time.time()
                print(name,pn,seed,run(name,param,seed),"%.1fs"%(time.time()-t),flush=True)

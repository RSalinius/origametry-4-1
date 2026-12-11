import sys,random,time; sys.path.insert(0,"scripts/al_discrepancy")
from lib import *
name,param=sys.argv[1],sys.argv[2]; seed=int(sys.argv[3])
rng=random.Random(seed)
eqs=build(name,param,rng)
print([sp.Poly(e,X,Y,Z,W).total_degree() for e in eqs])
t=time.time()
G=sp.groebner(eqs,X,Y,Z,W,order="grevlex")
print("GB",len(G.exprs), time.time()-t,flush=True)
print("zero-dim:",G.is_zero_dimensional)
if G.is_zero_dimensional:
    for gens in [(X,Y,Z,W),(Y,X,Z,W),(X,Y,W,Z),(Z,W,X,Y)]:
        t=time.time()
        H=G.fglm("lex") if gens==(X,Y,Z,W) else sp.groebner(eqs,*gens,order="lex")
        f0=H.exprs[-1]
        v=gens[-1]
        print(v,"f0 deg",sp.Poly(f0,v).degree(), [(sp.Poly(f,v).degree(),m) for f,m in sp.factor_list(f0)[1]], "%.1f"%(time.time()-t),flush=True)

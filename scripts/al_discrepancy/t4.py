"""f0 en W mod p (carta pendiente) para ideales pesados."""
import sys,random,time; sys.path.insert(0,"scripts/al_discrepancy")
from lib import *
name=sys.argv[1]; seed=int(sys.argv[2]); p=32003
rng=random.Random(seed); eqs=build(name,"slope",rng)
t=time.time()
G=sp.groebner(eqs,X,Y,Z,W,order="grevlex",modulus=p)
print(name,"GB",len(G.exprs),"%.1f"%(time.time()-t),"zero-dim",G.is_zero_dimensional,flush=True)
if G.is_zero_dimensional:
    H=G.fglm("lex"); f0=H.exprs[-1]
    fp=flint.nmod_poly([int(c)%p for c in reversed(sp.Poly(f0,W).all_coeffs())],p)
    c,fs=fp.factor()
    print(" f0(W) deg",fp.degree(),sorted((f.degree(),m) for f,m in fs),"%.1f"%(time.time()-t),flush=True)

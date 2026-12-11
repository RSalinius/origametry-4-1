"""Tabla mod p (carta pendiente): grado de f0(W) sin saturar y saturando por N_a*N_b=(X^2+1)(Z^2+1);
dimension del cociente (= grado de f0 en una variable separadora generica) sin saturar."""
import sys,random,time,json; sys.path.insert(0,"scripts/al_discrepancy")
from lib import *
p=32003; T=sp.Symbol("T")
def f0deg(eqs,gens,var):
    G=sp.groebner(eqs,*gens,order="grevlex",modulus=p)
    if not G.is_zero_dimensional: return None
    H=G.fglm("lex"); f0=H.exprs[-1]
    return sp.Poly(f0,var).degree()
def qdim_sep(eqs,gens):
    # dimension del cociente via f0 de una forma lineal generica S = W + 3Z + 5Y + 7X
    S=sp.Symbol("S")
    eq2=eqs+[S-(W+3*Z+5*Y+7*X)]
    G=sp.groebner(eq2,X,Y,Z,W,S,order="grevlex",modulus=p)
    H=G.fglm("lex"); return sp.Poly(H.exprs[-1],S).degree()
res={}
for name in sys.argv[1].split(","):
    out=[]
    for seed in (1,2):
        rng=random.Random(seed); eqs=build(name,"slope",rng)
        t=time.time()
        a=f0deg(eqs,(X,Y,Z,W),W)
        b=f0deg(eqs+[T*(X**2+1)*(Z**2+1)-1],(T,X,Y,Z,W),W)
        c=f0deg(eqs+[T*(Z**2+1)-1],(T,X,Y,Z,W),W)
        d=f0deg(eqs+[T*(X**2+1)-1],(T,X,Y,Z,W),W)
        out.append((a,b,c,d))
    print(name,"f0(W) deg [unsat, sat NaNb, sat Nb, sat Na] seeds1,2:",out,flush=True)

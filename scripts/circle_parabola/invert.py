"""Inversion Phi: parametros -> octica monica en m (modelo circulo-parabola).
Parametrizacion sin redundancia: puntos (x,y), rectas (a,b,1) i.e. a x + b y + 1 = 0.
Parametros libres por axioma (fijando 'fix' = dict nombre->entero para cortes)."""
import sys, time, random, json
sys.path.insert(0,'scripts/circle_parabola')
from cp_model import *
import flint

def make(name):
    """devuelve (names_params, e1, e2) con simbolos sympy; lineas (a,b,1)."""
    if name=="5a10a":
        S=sp.symbols('p1 p2 q1 q2 a1 b1 a2 b2')
        P=S[0:2]; Q=S[2:4]; L1=(S[4],S[5],1); L2=(S[6],S[7],1)
        return S, AL5a(P,Q), AL10a(P,L1,L2)
    if name=="5a7b":
        S=sp.symbols('p1 p2 q1 q2 r1 r2 a b')
        P=S[0:2]; return S, AL5a(P,S[2:4]), AL7b(P,S[4:6],(S[6],S[7],1))
    if name=="7bb":
        S=sp.symbols('p1 p2 q1 q2 a1 b1 r1 r2 a2 b2')
        P=S[0:2]; return S, AL7b(P,S[2:4],(S[4],S[5],1)), AL7b(P,S[6:8],(S[8],S[9],1))
    raise ValueError(name)

def resultant_fl(name, fix=None):
    fix=fix or {}
    S,e1,e2=make(name)
    free=[s for s in S if str(s) not in fix]
    sub={s:fix[str(s)] for s in S if str(s) in fix}
    e1=e1.subs(sub); e2=e2.subs(sub)
    names=['u','m']+[str(s) for s in free]
    ctx=flint.fmpz_mpoly_ctx.get(names,'lex')
    gens=[u,m]+free
    cv=lambda e: ctx.from_dict({mon:int(c) for mon,c in sp.Poly(sp.expand(e),*gens).terms()})
    R=cv(e1).resultant(cv(e2),'u')
    cont,facs=R.factor()
    facs=[(f,e) for f,e in facs]
    return names, ctx, R, facs

def mcoeffs(F, theta, d=8):
    G=F.subs(theta)
    out=[0]*(d+1)
    for mon,c in G.to_dict().items():
        out[mon[1]]+=int(c)
    return out

if __name__=="__main__":
    name=sys.argv[1]
    names,ctx,R,facs=resultant_fl(name)
    print(name,names,[ (f.degrees(),e) for f,e in facs])

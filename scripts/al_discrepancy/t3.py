"""Estructura del ideal sin saturar (carta pendiente): dim del cociente, f0 en cada variable,
factores (con multiplicidad) y soluciones espurias."""
import sys,random,time,itertools; sys.path.insert(0,"scripts/al_discrepancy")
from lib import *
from sympy.polys.orderings import grevlex
def qdim(G):
    # monomios estandar: cuenta por fuerza bruta hasta grado 40
    lms=[sp.Poly(g,X,Y,Z,W).monoms(order="grevlex")[0] for g in G.exprs]
    cnt=0
    D=max(sum(l) for l in lms)*4
    # enumerar monomios con grado <=D
    for d in range(D+1):
        for e in itertools.product(range(d+1),repeat=3):
            if sum(e)<=d:
                mon=e+(d-sum(e),)
                if not any(all(mon[i]>=l[i] for i in range(4)) for l in lms): cnt+=1
    return cnt
name=sys.argv[1]; seed=int(sys.argv[2])
rng=random.Random(seed); eqs=build(name,"slope",rng)
G=sp.groebner(eqs,X,Y,Z,W,order="grevlex")
print(name,"zero-dim",G.is_zero_dimensional)
for v in (X,Y,Z,W):
    gens=[g for g in (X,Y,Z,W) if g!=v]+[v]
    H=sp.groebner(eqs,*gens,order="lex")
    f0=H.exprs[-1]
    print(" f0 en",v,sp.Poly(f0,v).degree(),[(sp.Poly(f,v).degree(),m,sp.factor(f) if sp.Poly(f,v).degree()<=2 else "") for f,m in sp.factor_list(f0)[1]])
# conteo de soluciones de cada tipo por radical: sqrt-free part de f0 en W
H=G.fglm("lex"); f0=H.exprs[-1]
print(" radical(f0 en W) grado",sp.Poly(sp.quo(f0,sp.gcd(f0,sp.diff(f0,W))),W).degree())
print(" dim cociente",qdim(G))

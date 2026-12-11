"""Barrido de datos compartidos (puntos/rectas repetidos) en carta pendiente."""
import sys,random,time,itertools; sys.path.insert(0,"scripts/al_discrepancy")
from lib import *
def partitions(n):
    def rec(i,cur,m):
        if i==n: yield tuple(cur); return
        for j in range(m+1):
            yield from rec(i+1,cur+[j],max(m,j+1))
    yield from rec(0,[],0)
name=sys.argv[1]; np_=int(sys.argv[2]); nl=int(sys.argv[3])
for pi in partitions(np_):
  for li in partitions(nl):
    rng=random.Random(7)
    try:
        eqs=build(name,"slope",rng,pidx=pi,lidx=li)
        G=sp.groebner(eqs,X,Y,Z,W,order="grevlex")
        if not G.is_zero_dimensional: print(pi,li,"pos-dim",flush=True); continue
        f0=G.fglm("lex").exprs[-1]
        print(pi,li,sp.Poly(f0,W).degree(),sorted((sp.Poly(f,W).degree(),m) for f,m in sp.factor_list(f0)[1]),flush=True)
    except Exception as e: print(pi,li,"err",e)

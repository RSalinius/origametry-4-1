"""5a10a: octica en u = Res_m(e1,e2) con corte de 2 parametros fijados a enteros; bloque afin-lineal maximo k_aff -> r=9-(k_aff+1)."""
import sys, itertools, random, json
sys.path.insert(0,'scripts/circle_parabola')
from invert import *
name=sys.argv[1]; elim=sys.argv[2] if len(sys.argv)>2 else 'm'
S,_,_=make(name); rng=random.Random(5)
out=[]
for cut in itertools.combinations([str(s) for s in S],2):
    fix={c:rng.randint(2,9) for c in cut}
    S_,e1,e2=make(name)
    free=[s for s in S_ if str(s) not in fix]
    sub={s:fix[str(s)] for s in S_ if str(s) in fix}
    e1=e1.subs(sub); e2=e2.subs(sub)
    keepv,elv=(u,m) if elim=='m' else (m,u)
    names=[str(elv),str(keepv)]+[str(s) for s in free]
    ctx=flint.fmpz_mpoly_ctx.get(names,'lex'); gens=[elv,keepv]+free
    cv=lambda e: ctx.from_dict({mon:int(c) for mon,c in sp.Poly(sp.expand(e),*gens).terms()})
    R=cv(e1).resultant(cv(e2),str(elv))
    if R.is_zero(): continue
    cont,facs=R.factor()
    big=[f for f,e in facs if f.degrees()[1]>=8]
    if not big: out.append((cut,'sin factor deg 8',[(f.degrees()[1]) for f,e in facs])); continue
    d=big[0].to_dict(); pn=names[2:]; n=len(pn)
    maxdeg=[max(mn[2+i] for mn in d) for i in range(n)]
    conf={(i,j) for mn in d for i in range(n) for j in range(i+1,n) if mn[2+i] and mn[2+j]}
    ok=[i for i in range(n) if maxdeg[i]<=1]; best=[]
    for r in range(len(ok),0,-1):
        best=[B for B in itertools.combinations(ok,r) if all((i,j) not in conf for i,j in itertools.combinations(B,2))]
        if best: break
    k=len(best[0]) if best else 0
    out.append((cut,k,[[pn[i] for i in B] for B in best][:2]))
    print(cut,'k_aff',k,[[pn[i] for i in B] for B in best][:2],flush=True)

"""Octica en u (variable de Fb) de las familias circulo-parabola: Res_m(e1,e2); bloque lineal maximo."""
import sys, itertools
sys.path.insert(0,'scripts/circle_parabola')
from invert import *
def analyze(name, fix=None):
    fix=fix or {}
    S,e1,e2=make(name)
    free=[s for s in S if str(s) not in fix]
    sub={s:fix[str(s)] for s in S if str(s) in fix}
    e1=e1.subs(sub); e2=e2.subs(sub)
    names=['m','u']+[str(s) for s in free]
    ctx=flint.fmpz_mpoly_ctx.get(names,'lex'); gens=[m,u]+free
    cv=lambda e: ctx.from_dict({mon:int(c) for mon,c in sp.Poly(sp.expand(e),*gens).terms()})
    R=cv(e1).resultant(cv(e2),'m')
    cont,facs=R.factor()
    print(name,'fix',fix,'factors (deg_u,nterms):',[(f.degrees()[1],len(f.to_dict()),e) for f,e in facs])
    big=[f for f,e in facs if f.degrees()[1]>=6]
    for f in big:
        d=f.to_dict(); pn=names[2:]; n=len(pn)
        maxdeg=[max(mn[2+i] for mn in d) for i in range(n)]
        conf={(i,j) for mn in d for i in range(n) for j in range(i+1,n) if mn[2+i] and mn[2+j]}
        ok=[i for i in range(n) if maxdeg[i]<=1]
        best=[]
        for r in range(len(ok),0,-1):
            best=[B for B in itertools.combinations(ok,r) if all((i,j) not in conf for i,j in itertools.combinations(B,2))]
            if best: break
        print('  deg_u',f.degrees()[1],'maxdeg',dict(zip(pn,maxdeg)),'nterms',len(d))
        print('  k_aff max =',len(best[0]) if best else 0,[[pn[i] for i in B] for B in best])
        for k in (0,1,7,8):
            vs=sorted({pn[i] for mn in d if mn[1]==k for i in range(n) if mn[2+i]})
            print('   u^%d'%k,vs)
for nm in sys.argv[1:]: analyze(nm)

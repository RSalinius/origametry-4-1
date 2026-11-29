import sys
sys.path.insert(0,'scripts/circle_parabola')
from invert import *
for nm in ['5a10a','5a7b','7bb']:
    S,e1,e2=make(nm)
    for lab,e in (('e1',e1),('e2',e2)):
        P=sp.Poly(sp.expand(e),u,m,*S)
        print(nm,lab,'deg u',P.degree(u),'deg m',P.degree(m),{str(s):P.degree(s) for s in S})
        # linear block in params (conflict graph, treating u,m as ring vars)
        Pc=sp.Poly(sp.expand(e),*S)
        mons=Pc.monoms()
        n=len(S); conf={(i,j) for mn in mons for i in range(n) for j in range(i+1,n) if mn[i] and mn[j]}
        print('   conflicts',[(str(S[i]),str(S[j])) for i,j in sorted(conf)])

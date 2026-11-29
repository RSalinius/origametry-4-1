"""Bloque lineal maximo (grafo de conflictos) de AL6ab5a7b/5a7a [Q1=P1] en varias coordenadas."""
import sys, itertools
sys.path.insert(0,'scripts')
import sympy as sp
fam=sys.argv[1]
if fam=='5a7b':
    import al6ab5a7b_slices as M_
    H=sp.expand(M_.octic_lin())
else:
    import al6ab5a7a_dedekind as M_
    H=sp.expand(M_.octic5a7aLin(M_.c,M_.s,M_.x0,M_.y0,M_.al,M_.be,M_.ga,M_.pp,M_.qq,M_.u))
c,s,x0,y0,u=M_.c,M_.s,M_.x0,M_.y0,M_.u
al,be,ga,pp,qq=M_.al,M_.be,M_.ga,M_.pp,M_.qq
A,B=sp.symbols('A B')
sol=sp.solve([2*c*x0+2*s*(1+y0)-A,4*s*x0-4*c*(1+y0)-B],[x0,y0],dict=True)[0]
HAB=sp.factor(sp.together(H.subs(sol,simultaneous=True)))
print('den',sp.fraction(HAB)[1])
HAB=sp.expand(sp.cancel(HAB))
def analyze(Hexpr,vars_,label):
    P=sp.Poly(Hexpr,u)
    mons=set()
    for (k,),co in P.terms():
        for mon in sp.Poly(co,*vars_).monoms(): mons.add(mon)
    n=len(vars_); maxd=[max(m[i] for m in mons) for i in range(n)]
    conf={(i,j) for m in mons for i in range(n) for j in range(i+1,n) if m[i] and m[j]}
    ok=[i for i in range(n) if maxd[i]<=1]
    best=None
    for r in range(len(ok),0,-1):
        bl=[B_ for B_ in itertools.combinations(ok,r) if all((i,j) not in conf for i,j in itertools.combinations(B_,2))]
        if bl: best=bl;break
    print(label,'maxdeg',dict(zip(map(str,vars_),maxd)))
    print('  k_max =',len(best[0]) if best else 0,[[str(vars_[i]) for i in b] for b in best] if best else '')
analyze(H,[c,s,x0,y0,al,be,ga,pp,qq],'(c,s,x0,y0 | L)')
analyze(HAB,[c,s,A,B,al,be,ga,pp,qq],'(c,s,A,B | L)')

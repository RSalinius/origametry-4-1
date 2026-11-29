"""AL6ab7aa (s=0, Q2=P1=(0,1), M1:x+g1=0, M2:y+g2=0): estructura afin-lineal (modelo de AL6ab7BringJerrard.lean)."""
import sympy as sp, itertools
c,x0,y0,A,B,x1,y1,g1,u,X1,Y1=sp.symbols('c x0 y0 A B x1 y1 g1 u X1 Y1')
T=-A*u**2+4*x0*u-B
H0=c*(4-u**2)*T**3+4*c*u*(-2*T**2*(4*u))+(u**3-c*(4-u**2)*x0-4*c*u*y0)*(T**2+64*u**2)*(4*u)
Hx=c*(4-u**2)*(64*u**2-T**2)*(4*u)+4*c*u*(64*u**2*T)
Hy=c*(4-u**2)*(64*u**2*T)+4*c*u*(T**2-64*u**2)*(4*u)
Hg=(u**2+4)*(T**2+64*u**2)*(4*u)
H=sp.expand(H0+x1*Hx+y1*Hy+g1*Hg)
P=sp.Poly(H,u)
print('deg u',P.degree())
for k in range(9):
    ck=P.coeff_monomial(u**k)
    print('u^%d'%k, 'vars',sorted(map(str,ck.free_symbols)) , 'nterms',len(sp.Poly(ck,c,x0,y0,A,B,x1,y1,g1).terms()) if ck!=0 else 0)
def blk(Hx_,vars_):
    mons=set()
    for (k,),co in sp.Poly(Hx_,u).terms():
        mons|=set(sp.Poly(co,*vars_).monoms())
    n=len(vars_); maxd=[max(m[i] for m in mons) for i in range(n)]
    conf={(i,j) for m in mons for i in range(n) for j in range(i+1,n) if m[i] and m[j]}
    ok=[i for i in range(n) if maxd[i]<=1]
    for r in range(len(ok),0,-1):
        bl=[b for b in itertools.combinations(ok,r) if all((i,j) not in conf for i,j in itertools.combinations(b,2))]
        if bl: return maxd,[[str(vars_[i]) for i in b] for b in bl]
print('orig', blk(H,[c,x0,y0,A,B,x1,y1,g1]))
H2=sp.expand(H.subs({x1:X1/c,y1:Y1/c}))
print('reparam (c,X1=c x1,Y1=c y1,g1)', blk(H2,[c,X1,Y1,g1,x0,y0,A,B]))

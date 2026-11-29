from sympy import *
u,y=symbols('u y')
def septic(a,b,c,d,e,f,sx,sy,Rx=0,Ry=1):
    # second parabola focus R=(Rx,Ry), directrix y=-1 ; M=(u,-1)
    nx,ny=u-Rx,-1-Ry
    k=(u**2+1-Rx**2-Ry**2)/2
    lam=2*(nx*sx+ny*sy-k)/(nx**2+ny**2)
    x=sx-lam*nx; yy=sy-lam*ny
    X=x-e; Y=yy-f
    T1=-a*c+2*a*e+b*d+1; T2=-2*a*d+2*a*f-2*b*c+2*b*e; T3=a*c-b*d+2*b*f+1
    cub=(X**2+Y**2)*(a*X+b*Y)+T1*X**2+T2*X*Y+T3*Y**2
    cub=together(cub); n=numer(cub)
    n=Poly(expand(n),u)
    # remove factors of (nx^2+ny^2)
    q=Poly(u**2+(ny)**2 if Rx==0 else (u-Rx)**2+ny**2,u)
    while True:
        qq,r=div(n,q)
        if r.is_zero: n=qq
        else: break
    return n
R=Rational
n=septic(R(1,2),0,-4,-1,1,2,1,0)
print("deg",n.degree())
g=Poly(n.as_expr().subs(u,2*y),y)   # slope of l2 = u/2
g=Poly(g.as_expr()/g.LC(),y); print("monic in slope:",g.as_expr())
print("factor:",factor_list(g.as_expr()))
D=discriminant(g.as_expr(),y); print("disc",factorint(D) if D!=0 else 0, "is square:",sqrt(abs(D)).is_Integer)
target=y**7+y**6-8*y**5+3*y**4+y**3-3*y**2+2*y-1
print("equals paper polynomial:",expand(g.as_expr()-target)==0)
print("paper disc",factorint(discriminant(target,y)))
# Galois via Dedekind: factor patterns mod primes
import os
from sympy import GF
pats=set()
from sympy import primerange
for p in primerange(5,400):
    if D%p==0: continue
    fl=Poly(target,y,modulus=p).factor_list()[1]
    pats.add(tuple(sorted(f.degree() for f,m in fl for _ in range(m))))
print("cycle types seen:",sorted(pats))

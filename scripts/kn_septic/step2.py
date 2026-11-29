from sympy import *
import pickle
a,b,c,d,e,f,u,W,t0,t1,t2,t3=symbols('a b c d e f u W t0 t1 t2 t3')
x=u**3/(u**2+4); y=-2*u**2/(u**2+4)
A=a  # use t-parametrization: a,b,c,d in terms of t
Ai=-(2*e+2*f*t0-t1-t3)/2
asol=1/Ai; bsol=t0*asol
csol=(2*e*t0**2+2*e-t0*t2-t1+t3)/(2*(t0**2+1))
dsol=(2*f*t0**2+2*f+t0*t1-t0*t3-t2)/(2*(t0**2+1))
# cubic divided by a: (X^2+Y^2)(X+t0 Y)+t1X^2+t2XY+t3Y^2 with X=x-e,Y=y-f
X=x-e; Y=y-f
cub=(X**2+Y**2)*(X+t0*Y)+t1*X**2+t2*X*Y+t3*Y**2
num=numer(together(cub)); den=denom(together(cub))
num=expand(num)
print("deg_u num",degree(num,u),"den",factor(den))
q,r=div(Poly(num,u),Poly(u**2+4,u))
print("rem by u^2+4:",r.as_expr()==0)
# is num divisible by (u^2+4)^k?
P=Poly(num,u); k=0
while True:
    q,r=div(P,Poly(u**2+4,u))
    if r.is_zero: P=q;k+=1
    else: break
print("divisible by (u^2+4)^",k,"deg now",P.degree())
G=P
# W=-u/2 -> u=-2W
g=expand(G.as_expr().subs(u,-2*W))
g=Poly(g,W)
lc=g.LC(); print("leading coeff:",factor(lc))
gm=Poly(expand(g.as_expr()/lc),W)
print("monic coefficients:")
for i,co in enumerate(gm.all_coeffs()): print(7-i, factor(co))
pickle.dump(gm.as_expr(),open('scripts/kn_septic/gW.pkl','wb'))
# linearity in t
for t in (t0,t1,t2,t3):
    print(t,"deg of monic coeffs:",[degree(numer(together(co)),t)-degree(denom(together(co)),t) if True else 0 for co in gm.all_coeffs()][:], )

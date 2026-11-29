import random, pickle
from sympy import *
import mpmath as mp
mp.mp.dps=60
e,nu,W,u,z=symbols('e nu W u z')
a1,a2,a3,a4,a5=symbols('a1:6')
a,b,c,d,f=symbols('a b c d f')
random.seed(7)
# random rational septic target
q=[Rational(random.randint(-9,9),random.randint(1,4)) for _ in range(7)]
w=symbols('w')
tg=w**7+sum(q[i]*w**i for i in range(7))
tg=w**7+q[6]*w**6+q[5]*w**5+q[4]*w**4+q[3]*w**3+q[2]*w**2+q[1]*w+q[0]
print("target:",tg)
tau=-q[6]/7
V=symbols('V')
cen=Poly(expand(tg.subs(w,V+tau)),V)
b0,b1,b2,b3,b4,b5=[cen.coeff_monomial(V**k) for k in range(6)]
lam=b0/b1
A={a1:b5/lam**2,a2:b4/lam**3,a3:b3/lam**4,a4:b2/lam**5,a5:b1/lam**6}
print("a_i:",A)
P=pickle.load(open('scripts/kn_septic/pe.pkl','rb'))
Pn=Poly(expand(numer(together(P.subs(A)))),e)
print("p_e degree",Pn.degree(),"monoms",[m[0] for m in Pn.monoms()])
Pz=Poly(expand(Pn.as_expr().subs(e,sqrt(z))),z)   # even
print("quartic in z=e^2:",Pz.as_expr())
print("irreducible over Q (factor_list):",factor_list(Pz.as_expr())[1].__len__()==1)
# Galois (Dedekind) of quartic: factor patterns mod p
Zf=Pz.as_expr(); Zf=Poly(Zf*denom(together(Zf)),z)
D=discriminant(Zf.as_expr(),z)
print("disc of quartic is square:",sqrt(D).is_rational if D>0 else False, "sign",sign(D))
# resolvent cubic of quartic
mon=Poly(Zf.as_expr()/Zf.LC(),z); cc=mon.all_coeffs()
r3,r2,r1,r0=cc[1],cc[2],cc[3],cc[4]
res=Poly(z**3-r2*z**2+(r3*r1-4*r0)*z-(r3**2*r0-4*r2*r0+r1**2),z)
print("resolvent cubic:",res.as_expr()," irreducible:",len(factor_list(res.as_expr())[1])==1 and factor_list(res.as_expr())[1][0][1]==1 and degree(factor_list(res.as_expr())[1][0][0],z)==3)
pats={}
for p in primerange(3,300):
    if D%p==0 or Zf.LC()%p==0: continue
    fl=Poly(Zf.as_expr(),z,modulus=p).factor_list()[1]
    pt=tuple(sorted(g.degree() for g,m in fl for _ in range(m)))
    pats[pt]=pats.get(pt,0)+1
print("Dedekind cycle types of quartic in z:",pats)
# same for degree-8 poly in e
D8=discriminant(Pn.as_expr(),e); pats8={}
for p in primerange(3,300):
    if D8%p==0 or Pn.LC()%p==0: continue
    fl=Poly(Pn.as_expr(),e,modulus=p).factor_list()[1]
    pt=tuple(sorted(g.degree() for g,m in fl for _ in range(m)))
    pats8[pt]=pats8.get(pt,0)+1
print("Dedekind cycle types of degree-8 p_e:",pats8)
pickle.dump((tg,A,Pn.as_expr()),open('scripts/kn_septic/target.pkl','wb'))

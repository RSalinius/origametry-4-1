from sympy import *
import pickle
e,f,t0,t1,t2,t3,nu,W=symbols('e f t0 t1 t2 t3 nu W')
a1,a2,a3,a4,a5=symbols('a1:6')
s1,s2,s3,s4=symbols('s1:5')
g=pickle.load(open('scripts/kn_septic/gW.pkl','rb'))
g=Poly(g,W)
co={k:g.coeff_monomial(W**k) for k in range(8)}
co0={k:expand(v.subs(f,0)) for k,v in co.items()}
# linear block at f=0: s_i = c_{7-i}
sol=solve([co0[6]-s1,co0[5]-s2,co0[4]-s3,co0[3]-s4],[t0,t1,t2,t3],dict=True)[0]
for k,v in sol.items(): print(k,'=',factor(v))
C2=factor(co0[2].subs(sol)); C0=factor(co0[0].subs(sol))
print("C2(f=0)=",C2); print("C0(f=0)=",C0)
# target: s1=nu, s2=a4 nu^2/a5, ... c2=a1 nu^5/a5, c0=nu^7/a5
subs={s1:nu,s2:a4*nu**2/a5,s3:a3*nu**3/a5,s4:a2*nu**4/a5}
E0=numer(together(C0.subs(subs)-nu**7/a5)); E2=numer(together(C2.subs(subs)-a1*nu**5/a5))
E0=factor(E0);E2=factor(E2); print("E0",E0);print("E2",E2)
R=resultant(Poly(E0,nu).as_expr(),Poly(E2,nu).as_expr(),nu)
R=factor(R); print("resultant factors:")
fl=factor_list(R)
for fac,m in fl[1]:
    print(" mult",m,"deg_e",degree(fac,e),"total terms",len(Add.make_args(expand(fac))))
pickle.dump(fl,open('scripts/kn_septic/res.pkl','wb'))

from sympy import *
a,b,c,d,e,f,t0,t1,t2,t3,A,P,Q_=symbols('a b c d e f t0 t1 t2 t3 A P Q_')
# normalized by a: t1=-c+2e+t0 d+1/a etc.  unknowns A=1/a, c, d
eqs=[-c+2*e+t0*d+A-t1, -2*d+2*f-2*t0*c+2*t0*e-t2, c-t0*d+2*t0*f+A-t3]
sol=solve(eqs,[A,c,d],dict=True)[0]
for k,v in sol.items(): print(k,'=',factor(v))
# check forward map
a_=1/sol[A]; b_=t0*a_; c_=sol[c]; d_=sol[d]
T1=-a*c+2*a*e+b*d+1; T2=-2*a*d+2*a*f-2*b*c+2*b*e; T3=a*c-b*d+2*b*f+1
sub={a:a_,b:b_,c:c_,d:d_}
print([simplify(T.subs(sub)/a_ - t) for T,t in [(T1,t1),(T2,t2),(T3,t3)]])
# inverse: from (a,b,c,d) compute t's, then recover
t0v=b/a; 

import pickle
from sympy import *
import mpmath as mp
mp.mp.dps=50
e,nu,u,z,w=symbols('e nu u z w')
a1,a2,a3,a4,a5=symbols('a1:6'); s1,s2,s3,s4=symbols('s1:5')
tg,A,Pn=pickle.load(open('scripts/kn_septic/target.pkl','rb'))
# recompute lam, tau
q6=tg.coeff(w,6); tau=-q6/7
V=symbols('V'); cen=Poly(expand(tg.subs(w,V+tau)),V)
lam=cen.coeff_monomial(1)/cen.coeff_monomial(V)
Af={k:v for k,v in A.items()}
# family equations
E0=4*a2*e*nu**4 - a5*e**3 - 16*nu**7
E2=-16*a1*nu**5 + 4*a2*e*nu**4 + 8*a4*e*nu**2 + a5*e**3 - 4*a5*e**2*nu
Pc=Poly(Pn,e)
roots=mp.polyroots([mp.mpf(c.p)/c.q for c in Pc.all_coeffs()],maxsteps=500,extraprec=300)
print("p_e roots (e):",[mp.nstr(r,8) for r in roots])
# geometry: second cubic in u with symbolic a..d
a,b,c,d,f=symbols('a b c d f')
x=u**3/(u**2+4); y=-2*u**2/(u**2+4)
X=x-e; Y=y-0
T1=-a*c+2*a*e+b*d+1; T2=-2*a*d+2*a*0-2*b*c+2*b*e; T3=a*c-b*d+1
cub=numer(together((X**2+Y**2)*(a*X+b*Y)+T1*X**2+T2*X*Y+T3*Y**2))
cubP=Poly(expand(cub),u)
q_=Poly(u**2+4,u); cubP,_r=div(cubP,q_)
assert _r.is_zero
tvals=[]
e0=roots[0]
# pick nu: common root
c_=lambda ex: complex(0)
Aval={k:mp.mpf(v.p)/v.q for k,v in Af.items()}
def ev(ex,**kw): 
    return ex.subs(kw)
nus=mp.polyroots(Poly(E0.subs({a1:0}),nu).all_coeffs() and [complex(x) for x in []] or [1],maxsteps=1) if False else None
E0n=Poly(E0.subs({a2:Af[a2],a5:Af[a5]}),nu,e)
coefE0=Poly(E0.subs({a2:Rational(Af[a2]),a5:Rational(Af[a5])}).subs(e,sympify(mp.nstr(e0.real,50))+I*sympify(mp.nstr(e0.imag,50))),nu).all_coeffs()
nrs=mp.polyroots([mp.mpc(complex(0)) if False else mp.mpmathify(str(N(cf,50))) for cf in coefE0],maxsteps=800,extraprec=400)
E2f=lambdify((nu,e),E2.subs({a1:Rational(Af[a1]),a2:Rational(Af[a2]),a4:Rational(Af[a4]),a5:Rational(Af[a5])}),'mpmath')
best=min(nrs,key=lambda n:abs(E2f(n,e0)))
print("nu =",mp.nstr(best,12),"|E2|=",mp.nstr(abs(E2f(best,e0)),5))
nuv=best
Af5={k:Rational(v) for k,v in Af.items()}
s1v=nuv; s2v=Aval[a4]*nuv**2/Aval[a5]; s3v=Aval[a3]*nuv**3/Aval[a5]; s4v=Aval[a2]*nuv**4/Aval[a5]
ev_=e0
t0v=(-3*ev_**2+4*ev_*s1v-4*s4v)/(4*ev_)
t1v=-(-3*ev_**2+4*s4v)/(2*ev_)
t2v=(-3*ev_**2+4*ev_*s1v-4*s2v)/2
t3v=-(-ev_**3+2*ev_**2*s1v-4*ev_*s2v-4*ev_+8*s3v)/4
# Lemma 2 inversion at f=0
av=2/(2*ev_*1-0-t1v-t3v)*(-1)  # a = 1/A, A=(t1+t3-2e)/2
Ai=(t1v+t3v-2*ev_)/2; av=1/Ai; bv=t0v*av
cv=(2*ev_*t0v**2+2*ev_-t0v*t2v-t1v+t3v)/(2*(t0v**2+1))
dv=(t0v*t1v-t0v*t3v-t2v)/(2*(t0v**2+1))
print("a,b,c,d =",[mp.nstr(x,10) for x in (av,bv,cv,dv)])
sub=lambdify((a,b,c,d,e),cubP.as_expr(),'mpmath')
# coefficients in u
coeffs=[]
for m,co in zip(cubP.monoms(),cubP.coeffs()):
    coeffs.append((m[0],lambdify((a,b,c,d,e),co,'mpmath')(av,bv,cv,dv,ev_)))
deg=max(m for m,_ in coeffs); arr=[0]*(deg+1)
for m,v in coeffs: arr[deg-m]=v
print("degree in u:",deg)
ur=mp.polyroots(arr,maxsteps=800,extraprec=400)
Wf=sorted([-r/2 for r in ur],key=lambda x:(mp.re(x),mp.im(x)))
# expected roots: W = nu*lam/(w_i - tau)
wr=mp.polyroots([mp.mpf(co.p)/co.q for co in Poly(tg,w).all_coeffs()],maxsteps=800,extraprec=400)
expW=[mp.mpmathify(str(N(nuv*mp.mpmathify(str(N(lam,50)))/(wi-mp.mpmathify(str(N(tau,50)))),50))) if False else nuv*mp.mpf(lam.p)/lam.q/(wi-mp.mpf(tau.p)/tau.q) for wi in wr]
expW=sorted(expW,key=lambda x:(mp.re(x),mp.im(x)))
print("max |W_geom - nu*lam/(w_i-tau)| =",mp.nstr(max(abs(x-y) for x,y in zip(Wf,expW)),5))
# invert: w = tau + nu*lam/W
back=sorted([mp.mpf(tau.p)/tau.q+nuv*mp.mpf(lam.p)/lam.q/Wi for Wi in Wf],key=lambda x:(mp.re(x),mp.im(x)))
wr_s=sorted(wr,key=lambda x:(mp.re(x),mp.im(x)))
print("max |w_back - w_target|:",mp.nstr(max(abs(x-y) for x,y in zip(back,wr_s)),5))

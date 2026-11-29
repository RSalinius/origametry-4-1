from sympy import *
a,b,c,d,e,f,s,u,X,Y,W,t0,t1,t2,t3=symbols('a b c d e f s u X Y W t0 t1 t2 t3')
Mx=-(1+b*s)/a; My=s
nx,ny=Mx-c,My-d
k=(Mx**2+My**2-c**2-d**2)/2
lam=2*(nx*e+ny*f-k)/(nx**2+ny**2)
Xr=cancel(-lam*nx); Yr=cancel(-lam*ny)   # centred at Q
T1=-a*c+2*a*e+b*d+1; T2=-2*a*d+2*a*f-2*b*c+2*b*e; T3=a*c-b*d+2*b*f+1
cub=(Xr**2+Yr**2)*(a*Xr+b*Yr)+T1*Xr**2+T2*Xr*Yr+T3*Yr**2
print("step1 cubic identity:",simplify(cancel(together(cub))))
# Lemma 2
A=2/(2*t0*f-t1-t3+2*e); B=t0*A
C=(2*t0**2*e-t0*t2-t1+t3+2*e)/(2*t0**2+2)*A  # guess: c has factor? test below

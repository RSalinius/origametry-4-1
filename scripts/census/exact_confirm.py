"""Confirmacion exacta: refina soluciones a alta precision, polinomio eliminante en una
coordenada generica t, reconstruccion racional, factorizacion sobre Q (flint)."""
import sys, re, sympy as sp, mpmath as mp
from fractions import Fraction
from flint import fmpz_poly, fmpq_poly
mp.mp.dps = int(sys.argv[2]) if len(sys.argv)>2 else 1500
u1,v1,u2,v2 = sp.symbols('u1 v1 u2 v2'); X=[u1,v1,u2,v2]
eqs=[]; sols=[]
for line in open(sys.argv[1]):
    if line.startswith('EQ '): eqs.append(sp.sympify(line[3:].strip(), locals=dict(u1=u1,v1=v1,u2=u2,v2=v2)))
    elif line.startswith('SOL '):
        a=[float(z) for z in line.split()[1:]]
        sols.append([complex(a[2*i],a[2*i+1]) for i in range(4)])
J = sp.Matrix(eqs).jacobian(X)
fe = sp.lambdify(X, eqs, 'mpmath'); fj = sp.lambdify(X, J, 'mpmath')
def newton(x0):
    x = mp.matrix([mp.mpc(z) for z in x0])
    for it in range(60):
        f = mp.matrix(fe(*x)); Jm = mp.matrix(fj(*x))
        dx = mp.lu_solve(Jm, -f); x += dx
        if mp.norm(dx) < mp.mpf(10)**(-mp.mp.dps+20): break
    return x
R = [newton(s) for s in sols]
coef = [1,2,-3,5] if len(sys.argv)<=3 else eval(sys.argv[3])
ts = [sum(c*xi for c,xi in zip(coef,x)) for x in R]
# polinomio monico
P=[mp.mpc(1)]
for t in ts:
    Q=[mp.mpc(0)]*(len(P)+1)
    for i,c in enumerate(P):
        Q[i]+=c; Q[i+1]-=c*t
    P=Q
# P[i] coef de T^(N-i)
N=len(ts); fr=[]; ok=True; D=10**(mp.mp.dps//3)
for c in P:
    if abs(c.imag) > mp.mpf(10)**(-mp.mp.dps//2): ok=False
    f = Fraction(int(mp.nint(c.real*10**(mp.mp.dps//2))), 10**(mp.mp.dps//2))  # truncated exact
    q = f.limit_denominator(D)
    if abs(mp.mpf(q.numerator)/q.denominator - c.real) > mp.mpf(10)**(-mp.mp.dps//2+10): ok=False
    fr.append(q)
den=1
for q in fr: den = den*q.denominator//__import__('math').gcd(den,q.denominator)
ip = fmpz_poly([int(q*den) for q in reversed(fr)])  # ascendente
cont, facs = ip.factor()
degs = sorted([(f.degree(), m) for f,m in facs], reverse=True)
sqf = all(m==1 for _,m in facs)
print("N=",N,"rational_ok=",ok,"max_den_digits=",len(str(den)),"factor_degrees=",degs,"squarefree=",sqf)

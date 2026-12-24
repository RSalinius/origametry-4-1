import sys,time;sys.path.insert(0,'scripts/circle_parabola')
from fl import *
S=sp.symbols('p1 p2 q1 q2 a1 b1 a2 b2')
P=(S[0],S[1]);Q=(S[2],S[3]);L1=(S[4],S[5],1);L2=(S[6],S[7],1)
e1=AL5a(P,Q);e2=AL10a(P,L1,L2)
names=['u','m']+[str(s) for s in S]
ctx=flint.fmpz_mpoly_ctx.get(names,'lex')
gens=[u,m]+list(S)
f1=to_fl(e1,gens,ctx);f2=to_fl(e2,gens,ctx)
t=time.time()
R=f1.resultant(f2,'u')
print('time',time.time()-t,'terms',len(R))
print(R.degrees())
fac=R.factor()
print([ (f.degrees(),e) for f,e in fac[1]], fac[0])

import random
from fractions import Fraction
R=fac[1][0][0]
def mcoeffs(F, theta):
    """coeficientes en m (grado 0..8) de F evaluado en theta (dict nombre->int)."""
    G=F.subs(theta)
    out=[0]*9
    for mon,c in G.to_dict().items():
        out[mon[1]]+=int(c)
    return out
rng=random.Random(5)
th={s:rng.randint(-9,9) for s in names[2:]}
print(th)
c=mcoeffs(R,th)
print('coef',c)
J=[]
for s in names[2:]:
    dc=mcoeffs(R.derivative(s),th)
    # c_i/L derivative
    row=[Fraction(dc[i]*c[8]-c[i]*dc[8],c[8]**2) for i in range(8)]
    J.append(row)
print('rank over Q of Jacobian:', sp.Matrix([[sp.Rational(x.numerator,x.denominator) for x in r] for r in J]).rank())

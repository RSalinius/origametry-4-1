import sys; sys.path.insert(0,'scripts/fibre_curves')
from model import *
import mpmath as mp
mp.mp.dps=50
th=sp.symbols('p1 p2 a1 a2 b1 b2'); bb,cc,dd,kk=sp.symbols('b c d kappa')
mm=sp.Symbol('m')
hs=[0]*9
for e,c in TERMS:
    t=sp.Integer(c)
    for x,k in zip(th,e[2:]): t*=x**k
    hs[e[0]]+=t
Ps=sp.symbols('P0:8')
Nn=sp.expand(sum((Ps[j] if j<8 else 1)*(mm+bb)**j*(cc*mm+dd)**(8-j) for j in range(9)))
ns=[Nn.coeff(mm,i) for i in range(9)]
F=[hs[i]-kk*ns[i] for i in range(9)]
X=list(th)+[bb,cc,dd,kk]
J=sp.Matrix(F).jacobian(X)
for seed in (1,2,3):
    x0,P=construct(seed)
    sub={**dict(zip(X,[sp.Rational(v.numerator,v.denominator) for v in x0])),**dict(zip(Ps,[sp.Rational(v.numerator,v.denominator) for v in P]))}
    Jn=J.subs(sub)
    A=mp.matrix(Jn.rows,Jn.cols)
    for i in range(Jn.rows):
        for j in range(Jn.cols): A[i,j]=mp.mpf(Jn[i,j].p)/Jn[i,j].q
    S=mp.svd_r(A,compute_uv=False)
    print(seed,[mp.nstr(s/S[0],3) for s in S], 'rank', sum(1 for s in S if s/S[0]>1e-25), 'exact rank', Jn.rank())

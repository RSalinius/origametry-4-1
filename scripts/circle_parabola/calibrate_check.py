"""Verifica numericamente las reflexiones de cp_model contra reflexion euclidea directa."""
import sys, random
sys.path.insert(0,"scripts/circle_parabola")
from cp_model import *
import sympy as sp
from fractions import Fraction as F
def refl_pt(Q, n, c):  # recta n.x + c = 0
    t = (n[0]*Q[0]+n[1]*Q[1]+c)/(n[0]**2+n[1]**2)
    return (Q[0]-2*t*n[0], Q[1]-2*t*n[1])
rng = random.Random(3)
bad = 0
for _ in range(20):
    mv = F(rng.randint(-5,5), rng.randint(1,4)); uv = F(rng.randint(-5,5), rng.randint(1,4))
    P = (rng.randint(-5,5), rng.randint(-5,5)); Q=(rng.randint(-5,5), rng.randint(-5,5))
    L = tuple(rng.randint(-5,5) for _ in range(3))
    s = {m:sp.Rational(mv.numerator,mv.denominator), u:sp.Rational(uv.numerator,uv.denominator)}
    # Fa: -m x + y + (m Px - Py) = 0
    na=(-mv,1); ca=mv*P[0]-P[1]
    nb=(2*uv,-4); cb=-uv**2
    # puntos
    ra = refl_pt(Q,na,ca); rb = refl_pt(Q,nb,cb)
    pa = [sp.nsimplify(x.subs(s)) for x in refa_pt(Q,P)]; pb=[x.subs(s) for x in refb_pt(Q)]
    okA = all(sp.simplify(pa[i]/pa[2]-sp.Rational(ra[i].numerator,ra[i].denominator))==0 for i in range(2))
    okB = all(sp.simplify(pb[i]/pb[2]-sp.Rational(rb[i].numerator,rb[i].denominator))==0 for i in range(2))
    # rectas: reflejar dos puntos de L y comparar
    def pts_on(L):
        a,b,g=L
        if b!=0: return [(0,F(-g,b)),(1,F(-g-a,b))]
        return [(F(-g,a),0),(F(-g,a),1)]
    pr=pts_on(L)
    def line_thru(p,q):
        return (p[1]-q[1], q[0]-p[0], p[0]*q[1]-p[1]*q[0])
    for tag,fn,ref in (("Fa", lambda L: [x.subs(s) for x in refa_ln(L,P)], lambda Q: refl_pt(Q,na,ca)),
                       ("Fb", lambda L: [x.subs(s) for x in refb_ln(L)], lambda Q: refl_pt(Q,nb,cb))):
        l = fn(L); q1,q2 = [ref((F(a),F(b))) for a,b in pr]
        ok = all(sp.simplify(l[0]*sp.Rational(q.numerator if hasattr(q,'numerator') else q)+0)==sp.simplify(l[0]*sp.Rational(q.numerator if hasattr(q,'numerator') else q)) for q in (0,)) 
        v1 = l[0]*sp.Rational(q1[0].numerator,q1[0].denominator)+l[1]*sp.Rational(q1[1].numerator,q1[1].denominator)+l[2]
        v2 = l[0]*sp.Rational(q2[0].numerator,q2[0].denominator)+l[1]*sp.Rational(q2[1].numerator,q2[1].denominator)+l[2]
        if sp.simplify(v1)!=0 or sp.simplify(v2)!=0: bad+=1; print("BAD line",tag)
    if not (okA and okB): bad+=1; print("BAD pt", okA, okB)
print("bad =", bad)

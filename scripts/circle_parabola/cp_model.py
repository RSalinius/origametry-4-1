"""Modelo circulo-parabola AL3a6b*: parabola x^2=4y (normalizada por semejanza),
Fb = tangente 2u x - 4y - u^2 = 0 (AL6b), Fa = recta de pendiente m por P (AL3a).
Convencion (Alperin-Lang Fig.4 / p.380): 'a' = el pliegue Fa actua sobre el objeto
(AL5a: Fa(Q) en Fb; AL7a: Fa(Q) en Fb(M); AL10a: Fb(Fa∩L1) en L2 [supuesto]).
"""
import sympy as sp, random
m, u = sp.symbols("m u")

def Rn():
    return sp.Matrix([[1-m**2, 2*m],[2*m, m**2-1]]), 1+m**2

def refa_pt(Q, P):   # homogeneo (X,Y,W), Q afin o homogeneo
    R, d = Rn(); Q = list(Q) + ([1] if len(Q)==2 else [])
    X,Y,W = Q
    v = R*sp.Matrix([X-P[0]*W, Y-P[1]*W])
    return (sp.expand(v[0]+d*P[0]*W), sp.expand(v[1]+d*P[1]*W), sp.expand(d*W))

def refa_ln(L, P):
    R, d = Rn(); n = sp.Matrix([L[0],L[1]]); g=L[2]
    n2 = R*n
    c = d*g + (n.T*(d*sp.Matrix(P) - R*sp.Matrix(P)))[0]
    return (sp.expand(n2[0]), sp.expand(n2[1]), sp.expand(c))

def refb_pt(Q):
    Q = list(Q) + ([1] if len(Q)==2 else [])
    X,Y,W = Q
    return ((4-u**2)*X+4*u*Y+u**3*W, 4*u*X+(u**2-4)*Y-2*u**2*W, (u**2+4)*W)

def refb_ln(L):
    a,b,g = L
    return (a*(4-u**2)+4*b*u, b*(u**2-4)+4*a*u, a*u**3+(g-2*b)*u**2+4*g)

def inc(p, l): return sp.expand(l[0]*p[0]+l[1]*p[1]+l[2]*p[2])
def cross(a,b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])

def Fa_line(P): return (-m, 1, m*P[0]-P[1])
FB = (2*u, -4, -u**2)

def AL5a(P,Q): return inc(refa_pt(Q,P), FB)
def AL5b(P,Q): return inc(refb_pt(Q), Fa_line(P))
def AL7a(P,Q,M): return inc(refa_pt(Q,P), refb_ln(M))
def AL7b(P,Q,M): return inc(refb_pt(Q), refa_ln(M,P))
def AL10a(P,L1,L2): return inc(refb_pt(cross(Fa_line(P),L1)), L2)
def AL10b(P,L1,L2): return inc(refa_pt(cross(FB,L1),P), L2)

def rnd(rng, k=9):
    while True:
        v = rng.randint(-k,k)
        if v: return v

def build(name, vals):
    """vals: lista plana de parametros; devuelve (eq1,eq2,nparam)."""
    it = iter(vals)
    P = (next(it), next(it))
    pt = lambda: (next(it), next(it))
    ln = lambda: (next(it), next(it), next(it))  # recta a,b,g -> 3 numeros (proyectivo)
    # se usan rectas con 3 numeros; g.d.l. efectivos 2 por recta
    if name == "5a7b": return AL5a(P,pt()), AL7b(P,pt(),ln())
    if name == "5b7a": return AL5b(P,pt()), AL7a(P,pt(),ln())
    if name == "7bb":  return AL7b(P,pt(),ln()), AL7b(P,pt(),ln())
    if name == "7aa":  return AL7a(P,pt(),ln()), AL7a(P,pt(),ln())
    if name == "7ab":  return AL7a(P,pt(),ln()), AL7b(P,pt(),ln())
    if name == "5a10a":
        e1 = AL5a(P,pt()); L1=ln(); L2=ln(); return e1, AL10a(P,L1,L2)
    if name == "7a10b":
        e1 = AL7a(P,pt(),ln()); L1=ln(); L2=ln(); return e1, AL10b(P,L1,L2)

NPAR = {"5a7b":9,"5b7a":9,"7bb":12,"7aa":12,"7ab":12,"5a10a":10,"7a10b":13}
EFF  = {"5a7b":8,"5b7a":8,"7bb":10,"7aa":10,"7ab":10,"5a10a":8,"7a10b":10}

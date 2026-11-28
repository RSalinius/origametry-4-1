"""Modelo del sistema F(theta,b,c,d,kappa; P)=0 para la familia A (AL3a6b7ab, M1=M2=D).
theta=(p1,p2,a1,a2,b1,b2): P=(p1,p2) punto de la circunferencia/parabola, Q1=(a1,a2), Q2=(b1,b2)."""
import json, random, sys
from fractions import Fraction as Fr
import sympy as sp
RAW = json.load(open('scripts/data/fibre_curves_H8A_raw.json'))
TERMS = [(eval(k), v) for k, v in RAW.items()]   # (m,u,p1,p2,a1,a2,b1,b2) exps
def H_coeffs_num(theta, one=Fr(1)):
    """coeficientes [h_0..h_8] de H_theta(m) (theta: 6 numeros)."""
    h = [0]*9
    for e, c in TERMS:
        term = c
        for x, k in zip(theta, e[2:]):
            if k: term = term * x**k
        h[e[0]] += term
    return h
def poly_mul(a, b):
    r = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i+j] += x*y
    return r
def N_coeffs(P, b, c, d):
    """P=[P0..P7] (P8=1). N(m)=sum_j P_j (m+b)^j (c m+d)^(8-j)."""
    Pf = list(P) + [1]
    def pw(p, k):
        r = [1]
        for _ in range(k): r = poly_mul(r, p)
        return r
    n = [0]*9
    for j in range(9):
        t = poly_mul(pw([b, 1], j), pw([d, c], 8-j))
        for i, x in enumerate(t): n[i] += Pf[j]*x
    return n
def F_num(x, P):
    theta = x[:6]; b, c, d, k = x[6:]
    h = H_coeffs_num(theta); n = N_coeffs(P, b, c, d)
    return [h[i] - k*n[i] for i in range(9)]
def construct(seed, lim=5):
    """theta0,g0 aleatorios racionales; P := transformada monica; devuelve (x0,P)."""
    rng = random.Random(seed)
    r = lambda: Fr(rng.randint(-lim, lim) or 1, rng.randint(1, 3))
    theta = [r() for _ in range(6)]; b, c, d = r(), r(), r()
    h = H_coeffs_num(theta)
    # P(x) ∝ (1-c x)^8 H((d x - b)/(1 - c x)) = sum_i h_i (d x - b)^i (1 - c x)^(8-i)
    def pw(p, k):
        res = [Fr(1)]
        for _ in range(k): res = poly_mul(res, p)
        return res
    Pt = [Fr(0)]*9
    for i in range(9):
        t = poly_mul(pw([-b, d], i), pw([Fr(1), -c], 8-i))
        for j, y in enumerate(t): Pt[j] += h[i]*y
    lead = Pt[8]
    P = [Pt[j]/lead for j in range(8)]
    n = N_coeffs(P, b, c, d)
    # kappa: h = kappa n
    i0 = max(range(9), key=lambda i: abs(n[i])); k = h[i0]/n[i0]
    x0 = theta + [b, c, d, k]
    return x0, P
if __name__ == "__main__":
    x0, P = construct(1)
    print([str(v) for v in F_num(x0, P)])
    json.dump({"x0": [str(v) for v in x0], "P": [str(v) for v in P]}, open('scripts/data/fibre_curves_A_point1.json', 'w'))

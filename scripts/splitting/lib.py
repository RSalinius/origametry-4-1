"""Biblioteca comun: ecuaciones de familias de dos parabolas (AL6ab*) y circulo-parabola (AL3a6b*),
eliminacion con python-flint (fmpz_mpoly) y factorizacion."""
import sys, math, random
import sympy as sp
import flint
from flint import fmpz_mpoly_ctx, fmpz_poly, nmod_poly

R = sp.Rational
t, u, m = sp.symbols("t u m")

_ctx = {}
def ctx_for(a, b):
    k = (str(a), str(b))
    if k not in _ctx:
        _ctx[k] = fmpz_mpoly_ctx.get((str(a), str(b)), "lex")
    return _ctx[k]

def to_flint(expr, a, b):
    P = sp.Poly(sp.expand(expr), a, b)
    items = P.terms()
    den = 1
    for _, c in items:
        q = sp.Rational(c).q
        den = den * q // math.gcd(den, q)
    d = {}
    for (i, j), c in items:
        d[(i, j)] = int(sp.Rational(c) * den)
    return ctx_for(a, b).from_dict(d)

def to_upoly(f, var_index):
    d = f.to_dict()
    deg = max((k[var_index] for k in d), default=0)
    co = [0] * (deg + 1)
    for k, c in d.items():
        co[k[var_index]] += int(c)
    return fmpz_poly(co)

def eliminate(e1, e2, elim, keep):
    f = to_flint(e1, keep, elim); g = to_flint(e2, keep, elim)
    r = f.resultant(g, str(elim))
    if r.is_zero():
        return None
    cont, facs = r.factor()
    out = []
    for fac, mult in facs:
        up = to_upoly(fac, 0)
        if up.degree() >= 1:
            out.append((up, mult))
    return out

def is_spurious(p):
    c = [int(x) for x in p.coeffs()]
    if len(c) == 3 and c[1] == 0 and c[0] == c[2] * 4:
        return True
    if len(c) == 3 and c[1] == 0 and c[0] == c[2]:
        return True
    if len(c) == 2 and c[0] == 0:
        return True
    return False

def degs(facs):
    if facs is None: return "ZERO"
    return sorted([(p.degree(), mu) for p, mu in facs if not is_spurious(p)], reverse=True)

def cycle_type(p_poly, p):
    cs = [int(x) % p for x in p_poly.coeffs()]
    if cs[-1] == 0:
        return None
    f = nmod_poly(cs, p)
    if f.gcd(f.derivative()).degree() > 0:
        return None
    _, fl = f.factor()
    out = []
    for g, e in fl:
        out += [g.degree()] * e
    return tuple(sorted(out))

def galois_report(poly, nprimes=300):
    d = poly.degree()
    primes = list(sp.primerange(5, 6000))[:nprimes]
    types = {}
    irr = None; cyc_d1 = None; odd = None; seen_q = set()
    for p in primes:
        ct = cycle_type(poly, p)
        if ct is None: continue
        types[ct] = types.get(ct, 0) + 1
        if ct == (d,) and irr is None: irr = p
        if ct == (1, d - 1) and cyc_d1 is None: cyc_d1 = p
        sgn_odd = (sum(k - 1 for k in ct) % 2 == 1)
        if sgn_odd and odd is None: odd = p
        for k in ct:
            if sp.isprime(k) and k >= 2:
                seen_q.add(k)
    return dict(d=d, irr_mod=irr, cycle_d1=cyc_d1, odd_perm=odd, prime_cycles=sorted(seen_q),
                types=sorted(types.items(), key=lambda kv: -kv[1])[:10])

def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def inc(pt, ln):
    return sp.expand(ln[0]*pt[0]+ln[1]*pt[1]+ln[2]*pt[2])

def ref_point_local(x, y, var, w=1):
    return ((4 - var**2)*x + 4*var*y + var**3*w, 4*var*x + (var**2 - 4)*y - 2*var**2*w, (var**2 + 4)*w)
def ref_line_local(a, b, g, var):
    return (a*(4 - var**2) + 4*b*var, b*(var**2 - 4) + 4*a*var, a*var**3 + (g - 2*b)*var**2 + 4*g)
def crease_local(var):
    return (2*var, -4, -(var**2))

class TP:
    """Marco 2: x_glob = x0 + (c x2 - s y2)/r2, y_glob = y0 + (s x2 + c y2)/r2."""
    def __init__(self, c, s, x0, y0):
        self.c, self.s, self.x0, self.y0 = map(R, (c, s, x0, y0))
        self.r2 = self.c**2 + self.s**2
    def pt_to_local(self, X, Y):
        c, s = self.c, self.s; dx, dy = X - self.x0, Y - self.y0
        return (c*dx + s*dy, -s*dx + c*dy)
    def pt_from_local(self, x2, y2):
        c, s = self.c, self.s
        return (self.x0 + (c*x2 - s*y2)/self.r2, self.y0 + (s*x2 + c*y2)/self.r2)
    def ln_to_local(self, L):
        c, s = self.c, self.s; ug, vg, wg = L
        return ((c*ug + s*vg)/self.r2, (-s*ug + c*vg)/self.r2, wg + ug*self.x0 + vg*self.y0)
    def ln_from_local(self, L):
        c, s = self.c, self.s; ub, vb, wb = L
        ug = c*ub - s*vb; vg = s*ub + c*vb
        return (ug, vg, wb - ug*self.x0 - vg*self.y0)
    def refb_pt_h(self, X, Y, W, var):
        c, s = self.c, self.s
        x2 = c*(X - self.x0*W) + s*(Y - self.y0*W)
        y2 = -s*(X - self.x0*W) + c*(Y - self.y0*W)
        xb, yb, db = ref_point_local(x2, y2, var, W)
        return (self.r2*self.x0*db + c*xb - s*yb, self.r2*self.y0*db + s*xb + c*yb, self.r2*db)
    def _refb_local(self, Q2, var):
        xb, yb, db = ref_point_local(Q2[0], Q2[1], var)
        c, s = self.c, self.s
        return (self.r2*self.x0*db + c*xb - s*yb, self.r2*self.y0*db + s*xb + c*yb, self.r2*db)
    def refb_ln(self, M2, var):
        return self.ln_from_local(ref_line_local(*M2, var))
    def b_line(self, var):
        return self.ln_from_local(crease_local(var))
    def F2(self): return self.pt_from_local(0, 1)
    def D2(self): return self.ln_from_local((0, 1, 1))
    def A2(self): return self.ln_from_local((1, 0, 0))
    def V2(self): return (self.x0, self.y0)

def tp_eq(kind, T, Q=None, M=None, L1=None, L2=None):
    """Q,M,L1,L2 en coordenadas GLOBALES; ecuacion en (t,u)."""
    if kind == "5a":
        return inc(ref_point_local(Q[0], Q[1], t), T.b_line(u))
    if kind == "5b":
        return inc(T._refb_local(T.pt_to_local(*Q), u), crease_local(t))
    if kind == "7a":
        return inc(ref_point_local(Q[0], Q[1], t), T.refb_ln(T.ln_to_local(M), u))
    if kind == "7b":
        return inc(T._refb_local(T.pt_to_local(*Q), u), ref_line_local(*M, t))
    if kind == "10a":   # Ref_b(a(t) cap L1) en L2
        X = cross(crease_local(t), L1)
        return inc(T.refb_pt_h(X[0], X[1], X[2], u), L2)
    if kind == "10aS":  # Ref_a(b(u) cap L1) en L2
        X = cross(T.b_line(u), L1)
        return inc(ref_point_local(X[0], X[1], t, X[2]), L2)
    raise ValueError(kind)

def cp_eq(kind, P, Q=None, M=None, L1=None, L2=None):
    Rm = sp.Matrix([[1 - m**2, 2*m], [2*m, m**2 - 1]]); d = 1 + m**2
    def refa_pt_(Qq):
        X, Y, W = (Qq[0], Qq[1], 1) if len(Qq) == 2 else Qq
        v = Rm*sp.Matrix([X - P[0]*W, Y - P[1]*W])
        return (v[0] + d*P[0]*W, v[1] + d*P[1]*W, d*W)
    def refa_ln_(L):
        n = sp.Matrix([L[0], L[1]]); g = L[2]; n2 = Rm*n
        cc = d*g + (n.T*(d*sp.Matrix(P) - Rm*sp.Matrix(P)))[0]
        return (n2[0], n2[1], cc)
    def refb_pt_(Qq):
        X, Y, W = (Qq[0], Qq[1], 1) if len(Qq) == 2 else Qq
        return ref_point_local(X, Y, u, W)
    Fa = (-m, 1, m*P[0] - P[1]); FB = crease_local(u)
    if kind == "5a": return inc(refa_pt_(Q), FB)
    if kind == "5b": return inc(refb_pt_(Q), Fa)
    if kind == "7a": return inc(refa_pt_(Q), ref_line_local(*M, u))
    if kind == "7b": return inc(refb_pt_(Q), refa_ln_(M))
    if kind == "10a": return inc(refb_pt_(cross(Fa, L1)), L2)
    if kind == "10b": return inc(refa_pt_(cross(FB, L1)), L2)
    raise ValueError(kind)

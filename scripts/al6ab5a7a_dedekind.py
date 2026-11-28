"""
AL6ab5a7a [Q1=P1]: modelo (traducido de Lean Origami/AL6ab5a7aOctic.lean), dominancia exacta
y N_inv exacto / Dedekind en el corte s = 0 con objetivo Bring-Jerrard.
Subcomandos: model | rank | explore | (ver main).
"""
import sympy as sp, random, sys, time, json, os

c, s, x0, y0, x2, y2, al, be, ga, pp, qq, u = sp.symbols('c s x0 y0 x2 y2 al be ga p q u')
Nv = [c, s, x0, y0]
Lv = [al, be, ga, pp, qq]

# ---------------- traduccion literal del Lean ----------------
def refX(x, y, t): return (4 - t**2)*x + 4*t*y + t**3
def refY(x, y, t): return 4*t*x + (t**2 - 4)*y - 2*t**2
def refZ(t): return t**2 + 4
def dualU(a, b, uu): return a*(4 - uu**2) + 4*b*uu
def dualV(a, b, uu): return b*(uu**2 - 4) + 4*a*uu
def dualW(a, b, g, uu): return a*uu**3 + (g - 2*b)*uu**2 + 4*g
def globalU(c_, s_, a, b, uu): return c_*dualU(a, b, uu) - s_*dualV(a, b, uu)
def globalV(c_, s_, a, b, uu): return s_*dualU(a, b, uu) + c_*dualV(a, b, uu)
def globalW(c_, s_, X0, Y0, a, b, g, uu):
    return dualW(a, b, g, uu) - globalU(c_, s_, a, b, uu)*X0 - globalV(c_, s_, a, b, uu)*Y0
def E_den(c_, s_, uu): return 2*c_*uu + 4*s_
def T_num(c_, s_, X0, Y0, uu):
    return uu**2 + (2*c_*X0 + 2*s_*(1 + Y0))*uu + (4*s_*X0 - 4*c_*(1 + Y0))
def refX_sc(x, y, T, E): return (4*E**2 - T**2)*E*x + 4*T*E**2*y + T**3
def refY_sc(x, y, T, E): return 4*T*E**2*x + (T**2 - 4*E**2)*E*y - 2*T**2*E
def refZ_sc(T, E): return (T**2 + 4*E**2)*E
def octic5a7aStep(c_, s_, X0, Y0, X2, Y2, a, b, g, T, E, uu):
    return (globalU(c_, s_, a, b, uu)*refX_sc(X2, Y2, T, E) + globalV(c_, s_, a, b, uu)*refY_sc(X2, Y2, T, E)
            + globalW(c_, s_, X0, Y0, a, b, g, uu)*refZ_sc(T, E))
def octic5a7aLinStep(c_, s_, X0, Y0, a, b, g, p_, q_, T, E, uu):
    Asc = (4 - uu**2)*(4*E**2 - T**2)*E + 16*uu*T*E**2
    Bsc = 4*T*E**2*(4 - uu**2) - 4*uu*(4*E**2 - T**2)*E
    return ((c_*Asc + s_*Bsc)*p_ + (s_*Asc - c_*Bsc)*q_ + globalU(c_, s_, a, b, uu)*T**3
            + globalV(c_, s_, a, b, uu)*(-2*T**2*E) + globalW(c_, s_, X0, Y0, a, b, g, uu)*refZ_sc(T, E))
def octic5a7a(c_, s_, X0, Y0, X2, Y2, a, b, g, uu):
    return octic5a7aStep(c_, s_, X0, Y0, X2, Y2, a, b, g, T_num(c_, s_, X0, Y0, uu), E_den(c_, s_, uu), uu)
def octic5a7aLin(c_, s_, X0, Y0, a, b, g, p_, q_, uu):
    return octic5a7aLinStep(c_, s_, X0, Y0, a, b, g, p_, q_, T_num(c_, s_, X0, Y0, uu), E_den(c_, s_, uu), uu)

_cache = {}
def build_M():
    """Matriz 9x5 M(N) con H = M L (coef u^0..u^8) de octic5a7aLin."""
    if 'M' in _cache: return _cache['M']
    H = sp.expand(octic5a7aLin(c, s, x0, y0, al, be, ga, pp, qq, u))
    P_ = sp.Poly(H, u)
    assert P_.degree() <= 8
    M = sp.zeros(9, 5)
    for k in range(9):
        ck = sp.expand(P_.coeff_monomial(u**k))
        for j, v in enumerate(Lv):
            M[k, j] = sp.expand(ck.coeff(v, 1))
        assert sp.expand(ck - sum(M[k, j]*Lv[j] for j in range(5))) == 0  # lineal homogeneo
    _cache['M'] = M
    return M

def check_model():
    Hf = sp.expand(octic5a7a(c, s, x0, y0, x2, y2, al, be, ga, u))
    Hl = sp.expand(octic5a7aLin(c, s, x0, y0, al, be, ga, al*x2 + be*y2, be*x2 - al*y2, u))
    assert sp.expand(Hf - Hl) == 0
    print("(i) octic5a7a == octic5a7aLin(p=al*x2+be*y2, q=be*x2-al*y2): OK (exacto)")
    lead = sp.Poly(Hf, u).coeff_monomial(u**8)
    assert sp.expand(lead - (c*al - s*be)) == 0
    print("(ii) coeficiente de u^8 == c*al - s*be: OK (exacto), grado exacto 8")
    h0 = sp.expand(Hf.subs({s: 0, u: 0}))
    assert sp.expand(h0 - 4*c*al*(-4*c*(1 + y0))**3) == 0
    print("(iii) s=0: H(0) == 4*c*al*(-4*c*(1+y0))^3: OK (exacto); p0 monico = 4*D^3, D=-4c(1+y0)")
    M = build_M()
    Hm = sum((M[k, :]*sp.Matrix(Lv))[0]*u**k for k in range(9))
    assert sp.expand(Hm - sp.expand(octic5a7aLin(c, s, x0, y0, al, be, ga, pp, qq, u))) == 0
    print("    M(N)*L == octic5a7aLin: OK (lineal homogeneo en L=(al,be,ga,p,q))")
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import new_octics_dominance as nd
    random.seed(7)
    for _ in range(3):
        vals = [random.randrange(1, nd.P) for _ in range(8)]  # c,s,x0,y0,beta,gamma,p,q ; alpha=1
        g0, dg = nd.eval_5a7a_lin([(v, 0) for v in vals])
        sub = dict(zip([c, s, x0, y0, be, ga, pp, qq], vals)); sub[al] = 1
        co = sp.Poly(sp.expand(octic5a7aLin(c, s, x0, y0, al, be, ga, pp, qq, u)).subs(sub), u).all_coeffs()[::-1]
        co = [int(x) % nd.P for x in co] + [0]*(9 - len(co))
        inv = pow(co[8], -1, nd.P)
        assert [(x*inv) % nd.P for x in co[:8]] == [int(x) % nd.P for x in g0]
    print("(iv) coincide con new_octics_dominance.eval_5a7a_lin (monico mod P=1000003, 3 puntos): OK")

# ---------------- Paso 2: dominancia exacta (rangos sobre Q) ----------------
from flint import fmpq, fmpq_mat, fmpq_poly

def rrat(rng):
    return sp.Rational(rng.choice([-1, 1])*rng.randint(1, 9), rng.randint(1, 9))

def qrank(cols):
    """rango exacto sobre Q de una lista de vectores columna (sympy Rationals)."""
    if not cols: return 0
    n = len(cols[0])
    m = fmpq_mat(n, len(cols), [fmpq(int(cl[i].p), int(cl[i].q)) for i in range(n) for cl in cols])
    return m.rank()

def tangents(g0, mmax=4):
    """g0: lista de 8 coef monicos (u^0..u^7). Vectores t^m g'(t) mod g, m=0..3 (sympy Rationals)."""
    t = sp.Symbol('t')
    g = sp.Poly(sum(g0[k]*t**k for k in range(8)) + t**8, t, domain='QQ')
    gp = g.diff(t)
    out = []
    for m in range(mmax):
        r = (sp.Poly(t**m, t, domain='QQ')*gp).rem(g)
        co = [r.coeff_monomial(t**k) for k in range(8)]
        out.append(co)
    return out

def rank_full(npts=3, seed=5):
    M = build_M()
    Hs = [sp.expand((M[k, :]*sp.Matrix(Lv))[0]) for k in range(9)]
    allv = Nv + Lv
    J = sp.Matrix(Hs).jacobian(allv)
    rng = random.Random(seed)
    for _ in range(npts):
        pt = {v: rrat(rng) for v in allv}
        Jn = J.subs(pt)
        print("  (a) familia completa (c,s,x0,y0,al,be,ga,p,q) -> A^9: rango", qrank([list(Jn[:, j]) for j in range(9)]), "/ 9")

def rank_cut(label, fixed0, free_names, npts=2, seed=6):
    """Corte con 'fixed0' (dict, p.ej. {s:0}) y al=1: mapa a monicos."""
    M = build_M()
    sub0 = dict(fixed0); sub0[al] = 1
    Hs = [sp.expand((M[k, :]*sp.Matrix(Lv))[0].subs(sub0)) for k in range(9)]
    free = [v for v in Nv + Lv if v not in sub0]
    mon = [sp.together(Hs[k]/Hs[8]) for k in range(8)]
    J = sp.Matrix(mon).jacobian(free)
    rng = random.Random(seed)
    for _ in range(npts):
        pt = {v: rrat(rng) for v in free}
        g0 = [sp.Rational(sp.simplify(m.subs(pt))) for m in mon]
        Jn = J.subs(pt)
        cols = [list(Jn[:, j]) for j in range(len(free))]
        tv = tangents(g0)
        r_raw = qrank(cols)
        r2 = qrank(cols + tv[:2]) - qrank(tv[:2])
        r3 = qrank(cols + tv[:3]) - qrank(tv[:3])
        r4 = qrank(cols + tv[:4]) - qrank(tv[:4])
        print("  (b) %s (%d params %s): monicos %d/8 | mod Aff1 %d/6 | mod PGL2 %d/5 | mod Bring-Jerrard %d/4"
              % (label, len(free), [str(v) for v in free], r_raw, r2, r3, r4))

def run_rank():
    print("== Paso 2: rangos exactos sobre Q (jacobiano en puntos racionales aleatorios) ==")
    rank_full()
    M = build_M()
    n0 = sp.Matrix([0, 1, c*(1 + y0), 1, 0])
    assert (M.subs(s, 0)*n0).applyfunc(sp.expand) == sp.zeros(9, 1)
    print("  M(c,0,x0,y0)*(0,1,c(1+y0),1,0)^T == 0 (exacto): el nucleo de M tiene dim>=1 en s=0 (rango 4/5)")
    rank_cut("corte s=0", {s: 0}, None)
    rank_cut("corte c=0", {c: 0}, None)


# =====================================================================
# Paso 3: corte s = 0, bloque lineal 3x3 (calibre beta = 0) y sistema reducido en (c, X, eta)
#   K = 2 c x0, D = -4 c (1+y0), X = K^2, L = (1, 0, K gt, K pt, q), M/c.
#   Nucleo de M(N): n = (0, 1, -D/4, 1, 0)  (rango 4)  => beta es calibre.
#   Bloque: filas [7,6,5] x (gt,pt,q), det = 256 c^2 (2c-1)^3 (espurio: c=0, c=1/2).
#   Objetivo BJ: H(u)/c = u^8 + a4 s^4 u^4 + a3 s^5 u^3 + a2 s^6 u^2 + a1 s^7 u + a0 s^8,
#   lam = s^2 = eta^3, D = d0 eta^4 (=> a0 = 4 d0^3), a1 libre (determinado por la solucion).
# =====================================================================
Ks, Ds, Xs, gts, pts, qs, etas = sp.symbols('K D X gt pt q eta')
A4, A3, A2, A1, D0 = sp.symbols('a4 a3 a2 a1 d0')

def build_reduced():
    """filas rows[k](c,X,D;gt,pt,q) de H/c con L=(1,0,K gt,K pt,q) (impares divididas por K)."""
    if 'red' in _cache: return _cache['red']
    M = build_M().subs(s, 0)
    M = M.subs({x0: Ks/(2*c), y0: -Ds/(4*c) - 1}, simultaneous=True).applyfunc(lambda e: sp.cancel(e/c))
    Lsol = [1, 0, Ks*gts, Ks*pts, qs]
    rows = {}
    for k in range(0, 9):
        e = sp.expand(sum(M[k, j]*Lsol[j] for j in range(5)))
        if k % 2 == 1:
            e = sp.cancel(e/Ks)
        pk = sp.Poly(e, Ks)
        assert all(pk.nth(m) == 0 for m in range(1, pk.degree()+1, 2)), "paridad rota en k=%d" % k
        rows[k] = sp.expand(sum(pk.nth(2*m)*Xs**m for m in range(pk.degree()//2 + 1)))
    lin = (gts, pts, qs)
    z0 = {v: 0 for v in lin}
    A = sp.Matrix([[sp.diff(rows[k], v) for v in lin] for k in (7, 6, 5)])
    b = {k: rows[k].subs(z0) for k in rows}
    det = sp.factor(A.det())
    assert det == 256*c**2*(2*c - 1)**3, det
    adj = A.adjugate()
    w = adj*sp.Matrix([-b[7], -b[6], -b[5]])
    def P(k):
        return sp.expand(b[k]*A.det() + sum(sp.diff(rows[k], v)*w[i] for i, v in enumerate(lin)))
    out = dict(rows=rows, A=A, b=b, detA=A.det(), P={k: P(k) for k in (4, 3, 2, 1)})
    _cache['red'] = out
    return out

def reduced_system(a4, a3, a2, d0):
    """G4, G2, G3 (polinomios en c, X, eta) para la base (a4,a3,a2,d0); factores 2c-1 y potencias de eta quitados.
       G4 = P4/(256c^2) - a4 eta^6 (2c-1)^3         [fila u^4]
       G2 = P2/(256c^2) - a2 eta^9 (2c-1)^3         [fila u^2]
       G3 = X (P3/(256c^2))^2 - a3^2 eta^15 (2c-1)^6   [fila u^3, impar: K p3 = a3 s^5]"""
    R = build_reduced()
    d1 = (2*c - 1)**3
    sub = {Ds: d0*etas**4}
    lam = etas**3
    G4 = sp.cancel((R['P'][4]/(256*c**2)).subs(sub) - a4*lam**2*d1)
    G2 = sp.cancel((R['P'][2]/(256*c**2)).subs(sub) - a2*lam**3*d1)
    G3 = sp.cancel(Xs*(R['P'][3]/(256*c**2)).subs(sub)**2 - a3**2*lam**5*d1**2)
    return [sp.expand(G4), sp.expand(G2), sp.expand(G3)]

def base_from_z0(seed):
    """Base racional con solucion conocida: elige (c0, K0, d0, t) con eta0 = t^2 (=> s0 = t^3 racional),
       resuelve el bloque 3x3 y define (a4,a3,a2,d0) (a1 queda determinado). Devuelve base y solucion."""
    rng = random.Random(seed)
    R = build_reduced()
    c0 = sp.Rational(rng.randint(2, 7), rng.randint(2, 5))
    while c0 in (sp.Rational(1, 2), 0):
        c0 += 1
    K0 = sp.Rational(rng.randint(1, 5), rng.randint(1, 3))
    d0 = sp.Rational(rng.randint(1, 6), rng.randint(1, 3))
    t0 = sp.Rational(rng.randint(1, 3), rng.randint(1, 2))
    eta0 = t0**2; s0 = t0**3; lam0 = eta0**3; D0v = d0*eta0**4
    sub = {c: c0, Xs: K0**2, Ds: D0v}
    lin = (gts, pts, qs)
    Am = R['A'].subs(sub)
    v = Am.LUsolve(sp.Matrix([-R['b'][k].subs(sub) for k in (7, 6, 5)]))
    val = {lin[i]: v[i] for i in range(3)}
    Hk = {k: R['rows'][k].subs(sub).subs(val) for k in range(0, 9)}
    a4 = Hk[4]/lam0**2
    a3 = K0*Hk[3]/s0**5
    a2 = Hk[2]/lam0**3
    a1 = K0*Hk[1]/s0**7
    assert Hk[7] == 0 and Hk[6] == 0 and Hk[5] == 0
    return dict(a4=a4, a3=a3, a2=a2, a1=a1, d0=d0), dict(c=c0, K=K0, X=K0**2, eta=eta0, s=s0, D=D0v, gt=v[0], pt=v[1], q=v[2], t=t0)

def validate_known(seed):
    """Validacion exacta: la solucion conocida anula el sistema reducido Y el sistema original (octic5a7aLin de Lean)."""
    base, sol = base_from_z0(seed)
    G = reduced_system(base['a4'], base['a3'], base['a2'], base['d0'])
    sub = {c: sol['c'], Xs: sol['X'], etas: sol['eta']}
    red = [sp.simplify(g.subs(sub)) for g in G]
    # sistema original: N=(c, s=0, x0, y0), L=(1,0,K gt,K pt,q); H(u)/c vs u^8 + ...
    K0 = sol['K']
    x0v = K0/(2*sol['c']); y0v = -sol['D']/(4*sol['c']) - 1
    Lv_ = [1, 0, K0*sol['gt'], K0*sol['pt'], sol['q']]
    H = sp.expand(octic5a7aLin(sol['c'], 0, x0v, y0v, Lv_[0], Lv_[1], Lv_[2], Lv_[3], Lv_[4], u))
    s0 = sol['s']
    target = sp.expand(sol['c']*(u**8 + base['a4']*s0**4*u**4 + base['a3']*s0**5*u**3 + base['a2']*s0**6*u**2
                                 + base['a1']*s0**7*u + 4*base['d0']**3*s0**8))
    orig_ok = sp.expand(H - target) == 0
    # ademas: H(0) del Lean (teorema parallel_at_zero) y coeficientes por separado
    print("  base (a4,a3,a2,a1,d0) =", tuple(str(base[k]) for k in ('a4', 'a3', 'a2', 'a1', 'd0')))
    print("  solucion c=%s X=%s eta=%s (s=%s, D=%s)" % (sol['c'], sol['X'], sol['eta'], sol['s'], sol['D']))
    print("  sistema reducido G4,G2,G3 en la solucion:", red)
    print("  sistema original: octic5a7aLin(...) == c*(u^8+a4 s^4 u^4+...+4 d0^3 s^8): ", orig_ok)
    assert all(r == 0 for r in red) and orig_ok
    return base, sol


# =====================================================================
# Paso 4: eliminacion exacta (Z) + trabajo mod p (copiado/adaptado de al6ab5a7b_dedekind.py)
# =====================================================================
from flint import (fmpz_mpoly_ctx, nmod_mpoly_ctx, nmod_poly, fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx)
from al6ab5a7b_dedekind import (ratrec, make_primes, prod_ctx, summarize, cycle_parity, analyze_patterns)

def univ(E, p):
    n = E.degrees()[0]
    d = E.to_dict()
    return nmod_poly([int(d.get((k, 0, 0), 0)) for k in range(n + 1)], p)

def base_random(seed):
    rng = random.Random(seed)
    while True:
        a = [rng.choice([-1, 1])*rng.randint(1, 6) for _ in range(4)]
        if all(a):
            return dict(a4=sp.Integer(a[0]), a3=sp.Integer(a[1]), a2=sp.Integer(a[2]), d0=sp.Integer(a[3]))

def prepare(base):
    info = {}
    Gs = reduced_system(base['a4'], base['a3'], base['a2'], base['d0'])
    Gc = []
    for G in Gs:
        pl = sp.Poly(G, c, Xs, etas)
        den = sp.ilcm(*[sp.Rational(co).q for co in pl.coeffs()])
        Gc.append(sp.expand(G*den))
    red = []; mult = []
    for G in Gc:
        g = 1; mm = []
        for fac, m in sp.factor_list(G)[1]:
            if fac.is_number: continue
            if fac in (c, Xs, etas) or (len(fac.free_symbols) == 1 and sp.Poly(fac, c, Xs, etas).total_degree() == 1):
                mm.append((str(fac), m)); continue
            g *= fac**m
        red.append(sp.expand(g)); mult.append(mm)
    info["removed_factors"] = mult
    ctx = fmpz_mpoly_ctx.get(("c", "X", "eta"), "lex")
    g = [ctx.from_dict({m: int(co) for m, co in sp.Poly(x, c, Xs, etas).terms()}) for x in red]
    info["deg_g(c,X,eta)"] = [list(x.degrees()) for x in g]
    t0 = time.time()
    R = {(0, 1): g[0].resultant(g[1], "X"), (0, 2): g[0].resultant(g[2], "X"), (1, 2): g[1].resultant(g[2], "X")}
    info["deg_R(c,X,eta)"] = {str(k): list(v.degrees()) for k, v in R.items()}
    info["t_res_X"] = time.time() - t0
    facs = {k: [(f, m) for f, m in v.factor()[1] if sum(f.degrees()) > 1] for k, v in R.items()}
    info["t_factor_R"] = time.time() - t0
    def key(f): return tuple(sorted((m, int(v)) for m, v in f.to_dict().items()))
    common = set(key(f) for f, m in facs[(0, 1)])
    for k in facs: common &= set(key(f) for f, m in facs[k])
    info["spurious_common_factor_degrees"] = [list(f.degrees()) for f, m in facs[(0, 1)] if key(f) in common]
    Bs = {}
    for k, fl in facs.items():
        sel = [f for f, m in fl if key(f) not in common]
        Bs[k] = [{m: int(v) for m, v in f.to_dict().items()} for f in sel]
        info["B%d%d_factor_degrees" % (k[0] + 1, k[1] + 1)] = [list(f.degrees()) for f in sel]
    d0 = sp.Rational(base['d0'])
    data = dict(g=[{m: int(v) for m, v in x.to_dict().items()} for x in g], B=Bs, d0=(int(d0.p), int(d0.q)))
    return data, info

def run_prime(p, data):
    t0 = time.time()
    ctx = nmod_mpoly_ctx.get(("c", "X", "eta"), p, "lex")
    to = lambda dct: ctx.from_dict({m: v % p for m, v in dct.items()})
    g = [to(x) for x in data["g"]]
    B = {k: prod_ctx(ctx, [to(d) for d in l]) for k, l in data["B"].items()}
    E = [univ(B[(0, 1)].resultant(B[(0, 2)], "eta"), p),
         univ(B[(0, 1)].resultant(B[(1, 2)], "eta"), p),
         univ(B[(0, 2)].resultant(B[(1, 2)], "eta"), p)]
    G = E[0].gcd(E[1]).gcd(E[2])
    out = dict(p=p, degE=[e.degree() for e in E], degG=G.degree(), genuine=[], spurious=[], unresolved=[])
    if G.degree() <= 0: return out
    fz = fmpz_mod_poly_ctx(p)
    for f, m in G.factor()[1]:
        dg = f.degree()
        fm = f*pow(int(f.leading_coefficient()), -1, p)
        if dg == 1:
            c0 = (-int(fm[0])) % p
            if c0 == 0 or (2*c0 - 1) % p == 0:
                out["spurious"].append((dg, m, "c=0 o 2c=1")); continue
            K = fq_default_ctx(p, 1); cb = K(c0)
        else:
            K = fq_default_ctx(modulus=fz([int(x) for x in fm.coeffs()])); cb = K.gen()
        PK = fq_default_poly_ctx(K)
        def ev_ce(F):
            cs = {}
            for mm, v in F.to_dict().items():
                cs.setdefault(mm[2], []).append((mm[0], int(v)))
            co = [K(0)]*(max(cs) + 1)
            for j, l in cs.items():
                sacc = K(0)
                for i, v in l: sacc += K(v)*cb**i
                co[j] = sacc
            return PK(co)
        h = ev_ce(B[(0, 1)]).gcd(ev_ce(B[(0, 2)])).gcd(ev_ce(B[(1, 2)]))
        Kf, cbf, PKf = K, cb, PK
        npts = 0; flags = []; unres = False
        for fac, mu in h.factor()[1]:
            if fac.degree() == 1 and fac.coeffs()[0] == 0: continue   # eta = 0
            K, cb, PK = Kf, cbf, PKf
            if fac.degree() != 1:
                if dg != 1:
                    unres = True; continue
                K = fq_default_ctx(modulus=fz([int(str(x)) for x in fac.coeffs()]))
                PK = fq_default_poly_ctx(K)
                cb = K(c0)
                eb = K.gen()
            else:
                eb = -fac.coeffs()[0]/fac.coeffs()[1]
            pols = []
            for gi in g:
                co = {}
                for mm, v in gi.to_dict().items():
                    co[mm[1]] = co.get(mm[1], K(0)) + K(int(v))*cb**mm[0]*eb**mm[2]
                pols.append(PK([co.get(k, K(0)) for k in range(max(co) + 1)]))
            gx = pols[0].gcd(pols[1]).gcd(pols[2])
            if gx.degree() >= 1 and (gx.degree() > 1 or mu > 1):
                flags.append("multi(gx=%d,mu=%d)" % (gx.degree(), mu))
            if gx.degree() == 1:
                Xb = -gx.coeffs()[0]/gx.coeffs()[1]
                if Xb == 0:
                    flags.append("degenerate(X0=True)")
                else:
                    npts += fac.degree() if dg == 1 else 1
        if unres: out["unresolved"].append((dg, m))
        if npts >= 1:
            out["genuine"].append(dict(deg=dg, mult=m, npts=npts, flags=flags, coeffs=[int(x) for x in fm.coeffs()]))
        else:
            out["spurious"].append((dg, m, flags))
    out["time"] = time.time() - t0
    return out


_DATA = {}
def _init(data): _DATA["d"] = data
def _work(p):
    try: return run_prime(p, _DATA["d"])
    except Exception as e: return dict(p=p, error=repr(e))

def main_run(argv):
    import argparse, math
    import multiprocessing as mp
    from collections import Counter
    from flint import fmpz_poly
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", default="r1")
    ap.add_argument("--nprimes", type=int, default=60)
    ap.add_argument("--workers", type=int, default=10)
    ap.add_argument("--small", type=int, default=3000)
    a = ap.parse_args(argv)
    here = os.path.dirname(os.path.abspath(__file__))
    os.makedirs(os.path.join(here, "data"), exist_ok=True)
    sol = None
    if a.base == "r1": base = base_random(1)
    elif a.base == "r2": base = base_random(7)
    else:
        base, sol = base_from_z0(int(a.base[1:]) if a.base[1:].isdigit() else 12)
    print("base (a4,a3,a2,d0) =", {k: str(v) for k, v in base.items()}, "sol=", sol, flush=True)
    t0 = time.time()
    data, info = prepare(base)
    print("prepare: %.1fs" % (time.time() - t0)); print(json.dumps(info, default=str), flush=True)
    primes = make_primes(a.nprimes)
    with mp.Pool(a.workers, initializer=_init, initargs=(data,)) as pool:
        res = pool.map(_work, primes, chunksize=1)
    print("primos procesados: %d (%.1fs)" % (len(res), time.time() - t0), flush=True)
    errs = [r for r in res if "error" in r]
    if errs: print("ERRORES:", errs[:2])
    res = [r for r in res if "error" not in r]
    tots = Counter(summarize(r)[0] for r in res)
    N_gen = tots.most_common(1)[0][0]
    print("grados genuinos totales por primo (hist):", dict(tots), " -> modal", N_gen)
    good = [r for r in res if summarize(r)[0] == N_gen and summarize(r)[1]]
    print("primos buenos:", len(good), " (primos usados: %d)" % len(res))
    print("patrones de factores genuinos mod p (primeros 5 primos):", [(r["p"], sorted(x["deg"] for x in r["genuine"])) for r in res[:5]])
    print("espurios mod p (primer primo):", res[0]["spurious"], " no resueltos:", [r["unresolved"] for r in res if r["unresolved"]][:3])
    out = dict(base={k: str(v) for k, v in base.items()}, sol={k: str(v) for k, v in sol.items()} if sol else None,
               info=info, N_genuine_total=N_gen, primes={},
               separation="c separa las hojas: por primo cada raiz genuina c tiene un unico (eta,X) (npts=1, sin flags)")
    for r in res:
        tot, clean, pat = summarize(r)
        out["primes"][str(r["p"])] = dict(total=tot, clean=clean, pattern_total=pat, degE=r["degE"], degG=r["degG"],
                                          spurious=[(d, m) for d, m, f in r["spurious"]], unresolved=r["unresolved"])
    polys = []
    for r in good:
        pol = nmod_poly([1], r["p"])
        for x in r["genuine"]: pol = pol*nmod_poly(x["coeffs"], r["p"])
        if pol.degree() != N_gen: continue
        polys.append((r["p"], [int(cc) for cc in pol.coeffs()]))
    print("polinomios genuinos mod p disponibles:", len(polys), flush=True)
    M = 1; resid = [0]*(N_gen + 1); nuse = len(polys) - 3
    for p, co in polys[:nuse]:
        for i in range(N_gen + 1):
            t = ((co[i] - resid[i])*pow(M, -1, p)) % p
            resid[i] += M*t
        M *= p
    rec = [ratrec(v, M) for v in resid]
    if any(x is None for x in rec):
        print("RECONSTRUCCION RACIONAL FALLA con %d primos (%d bits)" % (nuse, M.bit_length()))
        out["crt"] = "failed"
    else:
        den = 1
        for n, d in rec: den = den*d//math.gcd(den, d)
        icoef = [n*(den//d) for n, d in rec]
        print("reconstruido con %d primos (%d bits); den bits=%d; max coef bits=%d" %
              (nuse, M.bit_length(), den.bit_length(), max(abs(x) for x in icoef).bit_length()), flush=True)
        ok = True
        for p, co in polys[nuse:]:
            red = [(n*pow(d, -1, p)) % p for n, d in rec]
            ok = ok and (red == co)
        print("verificacion con primos reservados:", ok, flush=True)
        out["crt"] = dict(ok=ok, nprimes=nuse, den_bits=den.bit_length())
        if ok:
            Fz = fmpz_poly(icoef)
            t1 = time.time()
            content, facs = Fz.factor()
            print("factorizacion Q: grados", sorted((f.degree(), m) for f, m in facs), "(%.1fs)" % (time.time() - t1), flush=True)
            out["Q_factor_degrees"] = sorted((f.degree(), m) for f, m in facs)
            out["Q_factors"] = {}
            if sol is not None:
                c0 = sp.Rational(sol["c"])
                for f, m in facs:
                    val = sum(int(co)*c0**i for i, co in enumerate(f.coeffs()))
                    if val == 0:
                        print("la coordenada c0=%s de la solucion conocida es raiz del factor Q de grado %d" % (c0, f.degree()))
                        out["z0_factor_degree"] = f.degree()
                if "z0_factor_degree" not in out: print("ATENCION: c0 no es raiz de ningun factor Q")
            from sympy import primerange
            extra = list(primerange(10**6, 10**6 + 40*a.small))[:a.small]
            for f, m in facs:
                N = f.degree(); cs = [int(x) for x in f.coeffs()]; lc = cs[-1]; pats = []
                for p in [int(r["p"]) for r in good] + extra:
                    if lc % p == 0: continue
                    fp = nmod_poly(cs, p)
                    if fp.gcd(fp.derivative()).degree() > 0: continue
                    pats.append((p, sorted(gg.degree() for gg, mm in fp.factor()[1])))
                cert = analyze_patterns(pats, N) if N > 4 else dict(irreducible=[], qcycle=[], odd=[])
                dist = Counter(tuple(pt) for _, pt in pats)
                odd1 = [(p, pt) for p, pt in pats if cycle_parity(pt) == 1]
                print("\nfactor Q de grado %d: primos usables=%d, irreducibles en %d, q-ciclo en %d, impares en %d" %
                      (N, len(pats), len(cert["irreducible"]), len(cert["qcycle"]), len(odd1)), flush=True)
                for p, d, pt in cert["qcycle"][:3]: print("   q-ciclo q=%d en p=%d patron=%s" % (d, p, pt))
                for p in cert["irreducible"][:2]: print("   irreducible mod p=%d" % p)
                for p, pt in odd1[:2]: print("   permutacion impar en p=%d patron=%s" % (p, pt))
                print("   patrones mas frecuentes:", [(list(k), v) for k, v in dist.most_common(8)])
                out["Q_factors"][str(N)] = dict(
                    coeff_bits=max(abs(x) for x in cs).bit_length(), n_primes=len(pats),
                    n_irreducible=len(cert["irreducible"]), irreducible_primes=cert["irreducible"][:5],
                    qcycle=[(p, d, pt) for p, d, pt in cert["qcycle"][:5]], n_qcycle=len(cert["qcycle"]),
                    n_odd=len(odd1), odd_examples=odd1[:5],
                    top_patterns=[(list(k), v) for k, v in dist.most_common(15)],
                    patterns_first200=[(p, pt) for p, pt in pats[:200]])
    with open(os.path.join(here, "data", "al6ab5a7a_dedekind_%s.json" % a.base), "w") as fh:
        json.dump(out, fh, default=str)
    print("total %.1fs" % (time.time() - t0))

if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'model'
    if cmd == 'model':
        check_model()
    elif cmd == 'rank':
        run_rank()
    elif cmd == 'prep':
        sd = int(sys.argv[2]) if len(sys.argv) > 2 else 1
        base = base_random(sd)
        print('base', base)
        t0 = time.time(); data, info = prepare(base)
        print(json.dumps(info, default=str)); print('prepare %.1fs' % (time.time() - t0))
        p = make_primes(1)[0]
        t0 = time.time(); r = run_prime(p, data)
        print({k: v for k, v in r.items() if k != 'genuine'}, [(x['deg'], x['mult'], x['npts'], x['flags']) for x in r['genuine']], 'time %.1f' % (time.time() - t0))
    elif cmd == 'run':
        main_run(sys.argv[2:])
    elif cmd == 'validate':
        for sd in (1, 2, 3):
            print('validacion semilla', sd); validate_known(sd)

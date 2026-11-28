"""Cortes (slices) de AL6ab5a7b [Q1=P1]: Fase 1 (estructura) y calculadora de grado mod p.
Modelo traducido de Lean Origami/AL6ab5a7bOctic.lean (octic5a7b, octic5a7bLin)."""
import sympy as sp, random, sys, time, json, os
from fractions import Fraction

c, s, x0, y0, x2, y2, al, be, ga, pp, qq, u = sp.symbols('c s x0 y0 x2 y2 al be ga p q u')
N = [c, s, x0, y0]
Lv = [al, be, ga, pp, qq]

def refX(x, y, v): return (4 - v**2)*x + 4*v*y + v**3
def refY(x, y, v): return 4*v*x + (v**2 - 4)*y - 2*v**2
def refZ(v): return v**2 + 4
def gX(x2, y2, u): return (c**2+s**2)*x0*refZ(u) + c*refX(x2, y2, u) - s*refY(x2, y2, u)
def gY(x2, y2, u): return (c**2+s**2)*y0*refZ(u) + s*refX(x2, y2, u) + c*refY(x2, y2, u)
def gZ(u): return (c**2+s**2)*refZ(u)
E_ = 2*c*u + 4*s
T_ = u**2 + (2*c*x0 + 2*s*(1+y0))*u + (4*s*x0 - 4*c*(1+y0))
def dU(T, E): return (al*(4*E**2 - T**2) + 4*be*T*E)*E
def dV(T, E): return (be*(T**2 - 4*E**2) + 4*al*T*E)*E
def dW(T, E): return al*T**3 + (ga - 2*be)*T**2*E + 4*ga*E**3

def octic_full():
    return dU(T_, E_)*gX(x2, y2, u) + dV(T_, E_)*gY(x2, y2, u) + dW(T_, E_)*gZ(u)

def octic_lin():
    T, E = T_, E_
    Asc = (4*E**2 - T**2)*(4 - u**2) + 16*u*T*E
    Bsc = 4*T*E*(4 - u**2) - 4*u*(4*E**2 - T**2)
    gx0 = (c**2+s**2)*x0*refZ(u) + c*u**3 + 2*s*u**2
    gy0 = (c**2+s**2)*y0*refZ(u) + s*u**3 - 2*c*u**2
    return E*((c*Asc + s*Bsc)*pp + (c*Bsc - s*Asc)*qq) + dU(T, E)*gx0 + dV(T, E)*gY0(gy0) + dW(T, E)*gZ(u)
def gY0(g): return g

_cache = {}
def build_M():
    """Matriz 9x5 M(N) con H = M L (coef u^0..u^8), sympy."""
    if 'M' in _cache: return _cache['M']
    H = sp.expand(octic_lin())
    P_ = sp.Poly(H, u)
    assert P_.degree() <= 8
    M = sp.zeros(9, 5)
    for k in range(9):
        ck = sp.expand(P_.coeff_monomial(u**k))
        for j, v in enumerate(Lv):
            M[k, j] = sp.expand(ck.coeff(v, 1))
    _cache['M'] = M
    return M

def check_model():
    """Lean: octic5a7b = octic5a7bLin(p=al x2+be y2, q=be x2-al y2); y comparacion con eval_5a7b (mod P)."""
    Hf = sp.expand(octic_full())
    Hl = sp.expand(octic_lin().subs({pp: al*x2+be*y2, qq: be*x2-al*y2}, simultaneous=True))
    assert sp.expand(Hf - Hl) == 0, "full != lin"
    # lider
    lead = sp.Poly(Hf, u).coeff_monomial(u**8)
    assert sp.expand(lead - (al*(s**2-c**2)+2*c*s*be)) == 0
    # s=0 constante
    h0 = Hf.subs({s: 0, u: 0})
    assert sp.expand(h0 - 4*c**2*al*(-4*c*(1+y0))**3) == 0
    # M*L == lin
    M = build_M()
    Hm = sum(M[k, :].dot(sp.Matrix(Lv))*u**k for k in range(9)) if False else sum((M[k, :]*sp.Matrix(Lv))[0]*u**k for k in range(9))
    assert sp.expand(Hm - sp.expand(octic_lin())) == 0
    # contra new_octics_dominance.eval_5a7b (modelo independiente, dual numbers mod P)
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import new_octics_dominance as nd
    P = nd.P
    random.seed(7)
    for _ in range(3):
        vals = [random.randrange(1, P) for _ in range(8)]  # c,s,x0,y0,x2,y2,beta,gamma ; alpha=1
        g0, dg = nd.eval_5a7b([(v, 0) for v in vals])
        sub = dict(zip([c, s, x0, y0, x2, y2, be, ga], vals)); sub[al] = 1
        co = sp.Poly(Hf.subs(sub), u).all_coeffs()[::-1]
        co = [int(x) % P for x in co] + [0]*(9-len(co))
        lc = co[8]; inv = pow(lc, -1, P)
        mon = [(x*inv) % P for x in co[:8]]
        assert mon == [int(x) % P for x in g0], "no coincide con eval_5a7b"
    print("check_model OK: full==lin, lider, s=0 cte, M*L, eval_5a7b (3 puntos mod P) ")


# =====================================================================
# Fase 2: construccion de F_i mod p con nmod_mpoly
# =====================================================================
import flint
from flint import nmod_mpoly_ctx, nmod_mpoly, nmod_mat, nmod

PR1 = (1 << 61) - 1
PR2 = (1 << 61) - 1  # se cambia por otro primo abajo
def next_prime(n):
    return int(sp.nextprime(n))
PR2 = next_prime((1 << 61) + 12345)

_Mterms = None
def Mterms():
    global _Mterms
    if _Mterms is None:
        M = build_M()
        _Mterms = [[sp.Poly(M[k, j], *N).terms() if M[k, j] != 0 else [] for j in range(5)] for k in range(9)]
    return _Mterms

def poly_eval_ctx(terms, imgs, pw):
    """terms: [((e_c,e_s,e_x0,e_y0), coeff)], imgs: lista de 4 nmod_mpoly; pw: cache potencias."""
    ctx = imgs[0].context()
    acc = ctx.from_dict({}) if hasattr(ctx, 'from_dict') else imgs[0]*0
    for ex, co in terms:
        t = ctx.from_dict({tuple([0]*ctx.nvars()): int(co) % ctx.modulus()})
        for i, e in enumerate(ex):
            if e:
                key = (i, e)
                if key not in pw:
                    pw[key] = imgs[i]**e
                t = t*pw[key]
        acc = acc + t
    return acc

# ---------- grupos: acciones sobre coeficientes (listas de 9 enteros mod p) ----------
GVARS = {'Aff1': ('lam', 'mu'), 'PGL2': ('a', 'b', 'g')}
G_ID = {'Aff1': {'lam': 1, 'mu': 0}, 'PGL2': {'a': 1, 'b': 0, 'g': 0}}

def act_expr(G, Pco, gv, one, ctx_zero):
    """P_g(u) coeficientes (lista 9) como elementos de anillo (nmod_mpoly o int mod p), gv: dict var->elemento.
    Aff1: P(lam u + mu).  PGL2: (g u+1)^8 P((a u+b)/(g u+1)). Devuelve lista de 9 elementos (u^0..u^8)."""
    # polinomios en u como listas de coeficientes
    def pmul(A, B):
        R = [ctx_zero]*(len(A)+len(B)-1)
        for i, x in enumerate(A):
            for j, y in enumerate(B):
                R[i+j] = R[i+j] + x*y
        return R
    def ppow(A, e):
        R = [one]
        for _ in range(e): R = pmul(R, A)
        return R
    out = [ctx_zero]*9
    if G == 'Aff1':
        lam, mu = gv['lam'], gv['mu']
        for k, pk in enumerate(Pco):
            t = ppow([mu, lam], k)
            for i, x in enumerate(t): out[i] = out[i] + pk*x
    else:
        a, b, g = gv['a'], gv['b'], gv['g']
        A = [b, a]; B = [one, g]
        Ap = [[one]]; Bp = [[one]]
        for _ in range(8):
            Ap.append(pmul(Ap[-1], A)); Bp.append(pmul(Bp[-1], B))
        for k, pk in enumerate(Pco):
            t = pmul(Ap[k], Bp[8-k])
            for i, x in enumerate(t): out[i] = out[i] + pk*x
    return out

def inv_g(G, gv, p):
    if G == 'Aff1':
        lam, mu = gv['lam'], gv['mu']; il = pow(lam, -1, p)
        return {'lam': il, 'mu': (-mu*il) % p}
    a, b, g = gv['a'], gv['b'], gv['g']; ia = pow(a, -1, p)
    return {'a': ia, 'b': (-b*ia) % p, 'g': (-g*ia) % p}

def rand_point(rng, p, special=None):
    pt = {v: rng.randrange(1, p) for v in ['c', 's', 'x0', 'y0']}
    return pt

def Mnum(ptN, p):
    """M(N) 9x5 enteros mod p."""
    T = Mterms()
    vals = [ptN['c'], ptN['s'], ptN['x0'], ptN['y0']]
    M = [[0]*5 for _ in range(9)]
    for k in range(9):
        for j in range(5):
            acc = 0
            for ex, co in T[k][j]:
                t = int(co) % p
                for v, e in zip(vals, ex):
                    if e: t = t*pow(v, e, p) % p
                acc = (acc + t) % p
            M[k][j] = acc
    return M

def build_solution(G, ptN, gv0, Lv0, p):
    """P = g0^{-1}.H0 ; devuelve (P, L*) con M(N0) L* = act(g0,P)."""
    M = Mnum(ptN, p)
    H0 = [sum(M[k][j]*Lv0[j] for j in range(5)) % p for k in range(9)]
    P = [x % p for x in act_expr(G, H0, inv_g(G, gv0, p), 1, 0)]
    Pg = [x % p for x in act_expr(G, P, gv0, 1, 0)]
    # Pg = const*H0
    k = max(i for i in range(9) if H0[i] % p)
    const = Pg[k]*pow(H0[k], -1, p) % p
    assert all((Pg[i] - const*H0[i]) % p == 0 for i in range(9))
    Ls = [x*const % p for x in Lv0]
    return P, Ls

def jac_checks(G, ptN, gv0, Lstar, P, p, fixed):
    """Jacobiano (mod p, por diferencias finitas exactas via sympy) de R = M(N)L - P_g respecto de (N, g, L).
    Devuelve rangos: total, y respecto de (variables libres, L)."""
    Msym = build_M()
    gnames = GVARS[G]
    gs = sp.symbols(' '.join(gnames))
    gsd = dict(zip(gnames, gs))
    Lsy = sp.Matrix(Lv)
    Hs = Msym*Lsy
    Pg = act_expr(G, [sp.Integer(x) for x in P], gsd, sp.Integer(1), sp.Integer(0))
    Rv = sp.Matrix([sp.expand(Hs[k] - Pg[k]) for k in range(9)])
    allv = N + list(gs) + Lv
    J = Rv.jacobian(allv)
    sub = {c: ptN['c'], s: ptN['s'], x0: ptN['x0'], y0: ptN['y0']}
    for n_, v in gv0.items(): sub[gsd[n_]] = v
    for v, x in zip(Lv, Lstar): sub[v] = x
    Jn = J.subs(sub)
    names = ['c', 's', 'x0', 'y0'] + list(gnames) + ['al', 'be', 'ga', 'p', 'q']
    def rk(cols):
        m = nmod_mat(9, len(cols), [int(Jn[i, j]) % p for i in range(9) for j in cols], p)
        return m.rank()
    # residuo
    res = Rv.subs(sub)
    assert all(int(x) % p == 0 for x in res), "el punto construido no es solucion"
    tot = rk(list(range(len(allv))))
    free_idx = [i for i, nm in enumerate(names) if nm not in fixed] 
    return tot, len(allv), rk(free_idx), len(free_idx)

# ---------- cortes ----------
ALLNAMES = lambda G: ['c', 's', 'x0', 'y0'] + list(GVARS[G])

class Cut:
    """conds: lista de ('fix', name) | ('set', name, val) | ('eq', name, other)."""
    def __init__(self, G, conds):
        self.G = G; self.conds = conds
    def label(self):
        out = []
        for cd in self.conds:
            if cd[0] == 'fix': out.append(f"{cd[1]}=rnd")
            elif cd[0] == 'set': out.append(f"{cd[1]}={cd[2]}")
            else: out.append(f"{cd[1]}={cd[2]}")
        return ', '.join(out)

def make_point(cut, rng, p):
    """punto (N0, g0, L*) y objetivo P compatible con las condiciones especiales del corte."""
    G = cut.G
    names = ALLNAMES(cut)  if False else ALLNAMES(G)
    val = {n: rng.randrange(2, p) for n in names}
    for cd in cut.conds:
        if cd[0] == 'set': val[cd[1]] = cd[2] % p
    for cd in cut.conds:
        if cd[0] == 'eq': val[cd[1]] = val[cd[2]]
    ptN = {n: val[n] for n in ['c', 's', 'x0', 'y0']}
    gv0 = {n: val[n] for n in GVARS[G]}
    L0 = [rng.randrange(1, p) for _ in range(5)]
    P, Ls = build_solution(G, ptN, gv0, L0, p)
    return ptN, gv0, Ls, P

def dominance(cut, ptN, gv0, Lstar, P, p):
    G = cut.G
    Msym = build_M()
    gnames = GVARS[G]
    gs = sp.symbols(' '.join(gnames)); gsd = dict(zip(gnames, gs))
    Hs = Msym*sp.Matrix(Lv)
    Pg = act_expr(G, [sp.Integer(x) for x in P], gsd, sp.Integer(1), sp.Integer(0))
    Rv = sp.Matrix([sp.expand(Hs[k] - Pg[k]) for k in range(9)])
    names = ALLNAMES(G)
    allv = N + list(gs) + Lv
    J = Rv.jacobian(allv)
    sub = {c: ptN['c'], s: ptN['s'], x0: ptN['x0'], y0: ptN['y0']}
    for n_, v in gv0.items(): sub[gsd[n_]] = v
    for v, x in zip(Lv, Lstar): sub[v] = x
    Jn = J.subs(sub)
    col = {nm: i for i, nm in enumerate(names)}
    fixed = {cd[1] for cd in cut.conds if cd[0] in ('fix', 'set')}
    eqs = {cd[1]: cd[2] for cd in cut.conds if cd[0] == 'eq'}
    groups = []
    for nm in names:
        if nm in fixed: continue
        if nm in eqs: continue
        g_ = [col[nm]] + [col[k] for k, v in eqs.items() if v == nm]
        groups.append(g_)
    for j in range(5): groups.append([9 - 5 + 4 + len(GVARS[G]) - 4 + j]) if False else None
    base = 4 + len(gnames)
    for j in range(5): groups.append([base + j])
    cols = [[sum(int(Jn[i, k]) for k in grp) % p for i in range(9)] for grp in groups]
    m = nmod_mat(9, len(groups), [cols[j][i] for i in range(9) for j in range(len(groups))], p)
    return m.rank(), len(groups)

def build_F(cut, ptN, gv0, P, p, rows=None, verbose=False):
    """Devuelve (unknown_names, ctx, Fs, Delta, info). Imagenes de las variables, eliminando L por Cramer."""
    G = cut.G
    names = ALLNAMES(G)
    fixedv = {}
    for cd in cut.conds:
        if cd[0] in ('fix', 'set'): fixedv[cd[1]] = {**ptN, **gv0}[cd[1]]
    eqs = {cd[1]: cd[2] for cd in cut.conds if cd[0] == 'eq'}
    unk = [nm for nm in names if nm not in fixedv and nm not in eqs]
    ctx = nmod_mpoly_ctx.get(tuple(unk), modulus=p)
    gens = dict(zip(unk, ctx.gens()))
    def img(nm):
        if nm in fixedv: return ctx.from_dict({(0,)*len(unk): fixedv[nm]})
        if nm in eqs: return img(eqs[nm])
        return gens[nm]
    imgs = [img(nm) for nm in ['c', 's', 'x0', 'y0']]
    pw = {}
    T = Mterms()
    zero = ctx.from_dict({})
    one = ctx.from_dict({(0,)*len(unk): 1})
    Mm = [[poly_eval_ctx(T[k][j], imgs, pw) for j in range(5)] for k in range(9)]
    gvi = {nm: img(nm) for nm in GVARS[G]}
    Pg = act_expr(G, [ctx.from_dict({(0,)*len(unk): x}) for x in P], gvi, one, zero)
    # elegir filas con Delta no nulo en el punto
    ptv = {**ptN, **gv0}
    pt_vals = [ptv[nm] for nm in unk]
    def ev(f): return int(f.subs(dict(zip(unk, pt_vals)))) if False else evalpt(f, unk, pt_vals, p)
    cand = rows or [[8, 7, 6, 5, 4], [8, 7, 6, 5, 3], [8, 7, 6, 4, 3], [8, 7, 5, 4, 3], [8, 6, 5, 4, 3], [7, 6, 5, 4, 3], [8, 7, 6, 2, 1]]
    Mnumv = [[evalpt(Mm[k][j], unk, pt_vals, p) for j in range(5)] for k in range(9)]
    R = None
    for r in cand:
        if nmod_mat(5, 5, [Mnumv[k][j] for k in r for j in range(5)], p).det() != 0:
            R = r; break
    if R is None: raise RuntimeError("sin menor 5x5 no nulo")
    def det(rowsM):
        n = len(rowsM)
        memo = {}
        def rec(i, used):
            if i == n: return one
            key = (i, used)
            if key in memo: return memo[key]
            acc = zero; sign = 1
            cnt = 0
            for j in range(n):
                if used >> j & 1: continue
                e = rowsM[i][j]
                if not e.is_zero():
                    t = e*rec(i+1, used | (1 << j))
                    acc = acc + t if (cnt % 2 == 0) else acc - t
                cnt += 1
            memo[key] = acc
            return acc
        return rec(0, 0)
    Delta = det([Mm[k] for k in R])
    Fs = []
    for i in range(9):
        if i in R: continue
        rowsM = [Mm[k] + [Pg[k]] for k in R] + [Mm[i] + [Pg[i]]]
        Fs.append(det(rowsM))
    return unk, ctx, Fs, Delta, R, Mm, Pg

def evalpt(f, unk, vals, p):
    """evalua nmod_mpoly en punto (enteros mod p) usando to_dict."""
    acc = 0
    for ex, co in f.to_dict().items():
        t = int(co)
        for e, v in zip(ex, vals):
            if e: t = t*pow(v, e, p) % p
        acc = (acc + t) % p
    return acc

# ---------- dominancia rapida (jacobiano simbolico cacheado, evaluacion entera exacta) ----------
_jac_cache = {}
def _jac_fn(G):
    if G in _jac_cache: return _jac_cache[G]
    gnames = GVARS[G]
    gs = sp.symbols(' '.join(gnames)); gsd = dict(zip(gnames, gs))
    ps = sp.symbols('P0:9')
    Hs = build_M()*sp.Matrix(Lv)
    Pg = act_expr(G, list(ps), gsd, sp.Integer(1), sp.Integer(0))
    Rv = sp.Matrix([sp.expand(Hs[k] - Pg[k]) for k in range(9)])
    allv = N + list(gs) + Lv
    J = Rv.jacobian(allv)
    f = sp.lambdify(list(allv) + list(ps), J.tolist(), 'math')
    fr = sp.lambdify(list(allv) + list(ps), Rv.tolist(), 'math')
    _jac_cache[G] = (f, fr)
    return _jac_cache[G]

def dominance_fast(cut, ptN, gv0, Lstar, P, p):
    G = cut.G
    f, fr = _jac_fn(G)
    args = [ptN['c'], ptN['s'], ptN['x0'], ptN['y0']] + [gv0[n] for n in GVARS[G]] + list(Lstar) + list(P)
    Rv = fr(*args)
    assert all(int(x[0]) % p == 0 for x in Rv), "punto no es solucion"
    Jn = f(*args)
    names = ALLNAMES(G)
    col = {nm: i for i, nm in enumerate(names)}
    fixed = {cd[1] for cd in cut.conds if cd[0] in ('fix', 'set')}
    eqs = {cd[1]: cd[2] for cd in cut.conds if cd[0] == 'eq'}
    groups = []
    for nm in names:
        if nm in fixed or nm in eqs: continue
        groups.append([col[nm]] + [col[k] for k, v in eqs.items() if v == nm])
    base = len(names)
    for j in range(5): groups.append([base + j])
    cols = [[sum(int(Jn[i][k]) for k in grp) % p for i in range(9)] for grp in groups]
    m = nmod_mat(9, len(groups), [cols[j][i] for i in range(9) for j in range(len(groups))], p)
    return m.rank(), len(groups)

# ---------- listas de cortes ----------
import itertools
SPECIALS = {
    'x0=0': ('set', 'x0', 0), 'y0=-1': ('set', 'y0', -1), 's=0': ('set', 's', 0),
    'c=0': ('set', 'c', 0), 'c=s': ('eq', 'c', 's'),
}
def special_g(G):
    if G == 'Aff1': return {'lam=1': ('set', 'lam', 1), 'mu=0': ('set', 'mu', 0)}
    return {'a=1': ('set', 'a', 1), 'b=0': ('set', 'b', 0), 'g=0': ('set', 'g', 0)}

def all_cuts(G):
    names = ALLNAMES(G); k = len(GVARS[G])
    out = []
    for sub in itertools.combinations(names, k):
        out.append(('generico', Cut(G, [('fix', n) for n in sub])))
    # especiales: 1-2 condiciones especiales + resto aleatorio
    spec = dict(SPECIALS); spec.update(special_g(G))
    for r in (1, 2):
        for combo in itertools.combinations(spec.keys(), r):
            conds = [spec[kk] for kk in combo]
            used = set(); ok = True
            for cd in conds:
                if cd[1] in used: ok = False
                used.add(cd[1])
            # c=s usa tambien 's': no combinar con s=0 / c=0
            if 'c=s' in combo and (('s=0' in combo) or ('c=0' in combo)): ok = False
            if 's=0' in combo and 'c=0' in combo: ok = False
            if not ok: continue
            rest = [n for n in names if n not in used and not ('c=s' in combo and n == 'c')]
            need = k - len(conds)
            for sub in itertools.combinations(rest, need):
                out.append(('especial:' + '+'.join(combo), Cut(G, conds + [('fix', n) for n in sub])))
    return out

def var_degs(Fs, unk):
    return [[int(x) for x in f.degrees()] for f in Fs]

def scan_stats(seed=11, p=PR1):
    rows = []
    rng = random.Random(seed)
    for G in ['Aff1', 'PGL2']:
        for kind, cut in all_cuts(G):
            ptN, gv0, Ls, P = make_point(cut, rng, p)
            t = time.time()
            rk, nv = dominance_fast(cut, ptN, gv0, Ls, P, p)
            tb = time.time()
            try:
                unk, ctx, Fs, D, R, Mm, Pg = build_F(cut, ptN, gv0, P, p)
                degs = var_degs(Fs, unk)
                tot = [int(f.total_degree()) for f in Fs]
                nt = [len(f) for f in Fs]
                dD = int(D.total_degree())
                err = None
            except Exception as e:
                unk = None; degs = tot = nt = dD = None; err = str(e)
            rows.append(dict(G=G, kind=kind, cut=cut.label(), dominant=(rk == nv == 9), rank=rk, nvars=nv,
                             unknowns=unk, F_vardegs=degs, F_totdeg=tot, F_terms=nt, Delta_deg=dD, err=err,
                             t_dom=tb - t, t_F=time.time() - tb))
            print(G, kind, cut.label(), 'DOM' if rk == nv == 9 else 'NO-DOM(%d/%d)' % (rk, nv), unk, tot, dD, err, flush=True)
    return rows

if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'check'
    if cmd == 'check':
        check_model()
    elif cmd == 'final':
        here = os.path.dirname(os.path.abspath(__file__))
        r1 = scan_stats(seed=11, p=PR1); r2 = scan_stats(seed=12, p=PR2)
        agree = all(a['dominant'] == b['dominant'] and a['F_totdeg'] == b['F_totdeg'] and a['Delta_deg'] == b['Delta_deg'] for a, b in zip(r1, r2))
        for a in r1:
            tg = a['F_totdeg']
            a['bezout_crude'] = None if (not tg or min(tg) < 0) else int(__import__('math').prod(tg))
            a['genuine_degree'] = None
            a['status'] = 'NO-DOMINANTE' if not a['dominant'] else 'EXPLOTA: grado genuino no calculado (resultantes iteradas inviables)'
        out = dict(
            phase1=dict(d_eff_affine=9, d_eff_projective=8, jacobian_rank_NL=9, kernel='vacio (sin homogeneidad en (c,s) ni simetria continua)',
                        rank_J_plus_Aff1_tangents=9, rank_J_plus_PGL2_tangents=9, orbit_dim_Aff1=2, orbit_dim_PGL2=3,
                        quotient_dim_Aff1=6, quotient_dim_PGL2=5, dim_V_P=dict(Aff1=2, PGL2=3),
                        M_degrees_in_N_rows0to8='[[8,8,7,6,6]x6,[6,6,5,4,4],[4,4,3,2,2],[2,2,0,0,0]]'),
            controls=dict(prime_independence_of_structure=bool(agree), primes=[PR1, PR2]),
            intermediate_c0_Aff1=dict(cut='Aff1: c=0, s=rnd (unk x0,y0,lam,mu), Delta=const, F vardegs [(4,4,8,8),(3,5,8,7),(3,6,8,6),(2,5,8,5)]',
                step1_elim_x0='res(F4,F3):(0,15,40,15) 816 terms; res(F4,F2):(0,17,40,17); res(F4,F1):(0,20,48,20); t<0.1s',
                step2_elim_y0='one bivariate resultant: degs (lam,mu)=(1280,207), 27016 terms, 32 s (spurious factors included); elim mu: (207,1025); elim lam: 0 (common factor)',
                conclusion='step 3 would be bivariate resultant of two ~1280x207 polys (univariate eliminant deg ~5e5): infeasible'),
            table=r1)
        json.dump(out, open(os.path.join(here, 'data', 'al6ab5a7b_slices.json'), 'w'), indent=1)
        print('agree', agree)
    elif cmd == 'scan':
        rows = scan_stats()
        json.dump(rows, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', 'al6ab5a7b_slices_scan.json'), 'w'), indent=1)

# ---------- eliminacion por resultantes iteradas ----------
def eliminate(Fs, unk, ctx, log=print, tmax=480, order=None):
    """Elimina variables dejando una univariada (ultima de 'order'). Devuelve (poly_univariado_en_ultima, trace)."""
    t0 = time.time()
    names = list(unk)
    order = order or names
    cur = [f for f in Fs if not f.is_zero()]
    trace = []
    for v in order[:-1]:
        vi = names.index(v)
        degs = [int(f.degrees()[vi]) for f in cur]
        # pivote: menor grado >0 en v
        cand = [(d, i) for i, d in enumerate(degs) if d > 0]
        if not cand: continue
        d, ip = min(cand)
        piv = cur[ip]
        new = []
        for i, f in enumerate(cur):
            if i == ip: continue
            if degs[i] == 0:
                new.append(f); continue
            r = piv.resultant(f, v)
            new.append(r)
            if time.time() - t0 > tmax: raise TimeoutError("eliminacion > %ds en var %s" % (tmax, v))
        new = [f for f in new if not f.is_zero()]
        info = dict(var=v, degs_before=degs, piv=ip, degs_after=[int(f.total_degree()) for f in new],
                    terms_after=[len(f) for f in new], t=time.time() - t0)
        trace.append(info); log(info)
        cur = new
    return cur, trace

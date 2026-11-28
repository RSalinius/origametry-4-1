import sys, json, time, random; sys.path.insert(0,'scripts/splitting')
from geo import *
import mpmath as mp
from fractions import Fraction

class Src:
    """rng falso: devuelve valores dados en orden; si no hay lista, graba semilla."""
    def __init__(self, seed=None, vals=None):
        self.r = random.Random(seed); self.vals = vals; self.i = 0; self.rec = []
    def randint(self, lo, hi):
        if self.vals is None:
            v = self.r.randint(lo, hi); self.rec.append(sp.Rational(v)); return v
        v = self.vals[self.i]; self.i += 1; return v

def inst_from(fam, spec, vals=None, seed=None):
    kind, eqs, slots = FAMS[fam]
    rng = Src(seed, vals)
    C = Ctx(kind, rng, spec.get("frame"))
    V = {}
    for s in slots:
        cond = spec.get(s)
        V[s] = C.point(cond, s) if slot_is_point(s) else C.line(cond, s)
    es = []
    for ax, args in eqs:
        kw = {k: V[v] for k, v in args.items()}
        es.append(tp_eq(ax, C.T, **kw) if kind == "tp" else cp_eq(ax, V["P"], **kw))
    return es[0], es[1], rng

def factor8(fam, spec, vals=None, seed=None, keep=None):
    e1, e2, rng = inst_from(fam, spec, vals, seed)
    kind = FAMS[fam][0]
    out = {}
    pairs = ((u, t), (t, u)) if kind == "tp" else ((u, m), (m, u))
    for el, ke in pairs:
        if keep and str(ke) != keep: continue
        f = eliminate(e1, e2, el, ke)
        if f is None: continue
        c8 = [p for p, mu in f if p.degree() == 8 and not is_spurious(p)]
        out[str(ke)] = c8[0] if c8 else None
    return out, rng

def jac_rank(fam, spec, keep, seed=5, nbits=100):
    f0, rng = factor8(fam, spec, seed=seed, keep=keep)
    base = rng.rec; n = len(base)
    if f0[keep] is None: return None
    def monic(p):
        cs = [sp.Rational(int(c)) for c in p.coeffs()]
        return [cs[i]/cs[8] for i in range(8)]
    a0 = monic(f0[keep])
    h = sp.Rational(1, 2**nbits)
    cols = []
    for j in range(n):
        v = list(base); v[j] = v[j] + h
        fj, _ = factor8(fam, spec, vals=v, keep=keep)
        if fj[keep] is None: cols.append(None); continue
        aj = monic(fj[keep])
        cols.append([(aj[i] - a0[i])/h for i in range(8)])
    mp.mp.dps = 120
    def rk(M, tol_exp=-18):
        A = mp.matrix(M)
        if A.rows == 0: return 0
        S = mp.svd_r(A, compute_uv=False)
        S = [abs(x) for x in S]
        smax = max(S)
        return sum(1 for x in S if x > smax*mp.mpf(10)**tol_exp), [mp.nstr(x/smax, 3) for x in S]
    a = [mp.mpf(a0[i].p)/mp.mpf(a0[i].q) for i in range(8)] + [mp.mpf(1)]
    v1 = [(i+1)*a[i+1] for i in range(8)]
    v2 = [(i-8)*a[i] for i in range(8)]
    v3 = [ (i+1-9)*(a[i-1] if i>0 else 0) + a[7]*a[i] for i in range(8)]
    good = [c for c in cols if c is not None]
    Jc = [[mp.mpf(x.p)/mp.mpf(x.q) for x in c] for c in good]   # lista de columnas
    def mat(vecs): return [[vv[i] for vv in vecs] for i in range(8)]
    def norm(vecs): 
        out = []
        for vv in vecs:
            s = mp.sqrt(sum(x*x for x in vv)) or 1
            out.append([x/s for x in vv])
        return out
    # escalar filas por 1/|a_i| aproximada para condicionar
    sc = [1/(1+abs(a[i])) for i in range(8)]
    def sc_rows(vecs): return [[vv[i]*sc[i] for i in range(8)] for vv in vecs]
    J = sc_rows(Jc); T1 = sc_rows([v1]); T2 = sc_rows([v2]); T3 = sc_rows([v3])
    r8, s8 = rk(mat(norm(J)))
    rA = rk(mat(norm(J + T1 + T2)))[0] - 2
    rP = rk(mat(norm(J + T1 + T2 + T3)))[0] - 3
    return dict(ndraws=n, rank_monic=r8, rank_modAff=rA, rank_modPGL2=rP, sv=s8)

if __name__ == "__main__":
    fam = sys.argv[1]; spec = json.loads(sys.argv[2]); keep = sys.argv[3]
    res = {"fam": fam, "spec": spec, "keep": keep}
    gal = []
    for seed in (31, 32):
        f, _ = factor8(fam, spec, seed=seed, keep=keep)
        p = f[keep]
        if p is None: gal.append(None); continue
        g = galois_report(p)
        gal.append(g)
    res["galois"] = gal
    t0 = time.time()
    res["jac"] = jac_rank(fam, spec, keep)
    res["time"] = time.time() - t0
    print(json.dumps(res, default=str))

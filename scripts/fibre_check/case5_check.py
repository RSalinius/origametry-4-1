"""
fibre_check / AL6ab5a7b (Q1=P1, s=0), base r1 = (-5,-3,-4,4,2): clasificacion factor a factor
del eliminante completo en c (nada se descarta antes de decidir).

Nivel Z: G1,G2,G3 (monicos en X); se registran TODOS los factores de G_i (los quitados son
monomios X, c, eta: factores de det/denominadores) y de R_ij = Res_X(G_i,G_j) (los quitados
son (2c-1) [factor de det] y el factor comun phi a las tres R_ij [componente espuria
{L=0, adj(M) r=0}, ver explore5b]).
Nivel F_p: E_k = Res_eta(B_a,B_b), G = gcd; cada factor irreducible f(c) de G se resuelve
exactamente (eta, X sobre F_p[c]/f) y se anota el motivo.
"""
import sys, os, time, json
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, ".."))
import al6ab5a7b_dedekind as B
import sympy as sp
from flint import (fmpz_mpoly_ctx, nmod_mpoly_ctx, nmod_poly, fmpz_poly,
                   fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx)

PARAMS = (-5, -3, -4, 4, 2)


def key(f):
    return tuple(sorted((m, int(v)) for m, v in f.to_dict().items()))


def zlevel():
    params = B.base_random(1)
    assert tuple(int(x) for x in params) == PARAMS
    c, X, eta, det, Gs = B.system(*params)
    rec = {"det": str(sp.factor(det)), "G_factors": []}
    Gc = []
    for G in Gs:
        pl = sp.Poly(G, c, X, eta)
        den = sp.ilcm(*[sp.Rational(co).q for co in pl.coeffs()])
        Gc.append(sp.expand(G * den))
    red = []
    for G in Gc:
        g = 1; lst = []
        for fac, m in sp.factor_list(G)[1]:
            if fac.is_number:
                continue
            if fac in (c, X, eta) or (len(fac.free_symbols) == 1 and sp.Poly(fac, c, X, eta).total_degree() == 1):
                lst.append(("QUITADO", str(fac), m)); continue
            g *= fac ** m
            lst.append(("conservado", list(sp.Poly(fac, c, X, eta).degree_list()), m))
        red.append(sp.expand(g)); rec["G_factors"].append(lst)
    ctx = fmpz_mpoly_ctx.get(("c", "X", "eta"), "lex")
    g = [ctx.from_dict({m: int(co) for m, co in sp.Poly(x, c, X, eta).terms()}) for x in red]
    rec["g_degrees(c,X,eta)"] = [list(x.degrees()) for x in g]
    rec["g_leading_coeff_X_is_1"] = []
    for x in g:
        d = x.to_dict(); dx = max(m[1] for m in d)
        rec["g_leading_coeff_X_is_1"].append(all(m[1] != dx or (m == (0, dx, 0) and v == 1) for m, v in d.items()) and
                                              sum(1 for m in d if m[1] == dx) == 1)
    R = {(0, 1): g[0].resultant(g[1], "X"), (0, 2): g[0].resultant(g[2], "X"), (1, 2): g[1].resultant(g[2], "X")}
    facs = {k: v.factor()[1] for k, v in R.items()}
    common = set(key(f) for f, m in facs[(0, 1)])
    for k in facs:
        common &= set(key(f) for f, m in facs[k])
    rec["R_factors"] = {}
    B_sets = {}
    for k, fl in facs.items():
        lst = []; keep = []
        for f, m in fl:
            d = list(f.degrees())
            if key(f) in common:
                lst.append(("QUITADO: comun a las tres R_ij (phi)", d, m))
            elif sum(d) == 1 and str(f) in ("2*c - 1", "-2*c + 1", "c - 1/2"):
                lst.append(("QUITADO: factor 2c-1 de det", d, m))
            elif sum(d) <= 1:
                lst.append(("QUITADO?? lineal no previsto: " + str(f), d, m))
            else:
                lst.append(("conservado", d, m)); keep.append(f)
        rec["R_factors"][str(k)] = lst
        B_sets[k] = [{m: int(v) for m, v in f.to_dict().items()} for f in keep]
    data = dict(g=[{m: int(v) for m, v in x.to_dict().items()} for x in g], B=B_sets, d0=(2, 1))
    return data, rec


def jac3(K, gs, pt):
    rows = []
    for gd in gs:
        row = []
        for v in range(3):
            s = K(0)
            for m, co in gd.items():
                if m[v] == 0: continue
                t = K(co * m[v])
                for w in range(3):
                    e = m[w] - (1 if w == v else 0)
                    if e: t *= pt[w] ** e
                s += t
            row.append(s)
        rows.append(row)
    det = K(1)
    for cidx in range(3):
        piv = next((r for r in range(cidx, 3) if rows[r][cidx] != 0), None)
        if piv is None: return K(0)
        if piv != cidx:
            rows[cidx], rows[piv] = rows[piv], rows[cidx]; det = -det
        det *= rows[cidx][cidx]
        inv = rows[cidx][cidx].inverse()
        for r in range(cidx + 1, 3):
            f = rows[r][cidx] * inv
            for k in range(cidx, 3): rows[r][k] -= f * rows[cidx][k]
    return det


def run_prime(p, data, detail=True):
    t0 = time.time()
    ctx = nmod_mpoly_ctx.get(("c", "X", "eta"), p, "lex")
    to = lambda dct: ctx.from_dict({m: v % p for m, v in dct.items()})
    gd_list = [{m: v % p for m, v in d.items()} for d in data["g"]]
    g = [to(x) for x in data["g"]]
    Bp = {}
    for k, l in data["B"].items():
        r = ctx.from_dict({(0, 0, 0): 1})
        for d in l: r *= to(d)
        Bp[k] = r
    def univ(E):
        n = E.degrees()[0]; d = E.to_dict()
        return nmod_poly([int(d.get((k, 0, 0), 0)) for k in range(n + 1)], p)
    E = [univ(Bp[(0, 1)].resultant(Bp[(0, 2)], "eta")), univ(Bp[(0, 1)].resultant(Bp[(1, 2)], "eta")),
         univ(Bp[(0, 2)].resultant(Bp[(1, 2)], "eta"))]
    out = dict(p=p, degE=[e.degree() for e in E], factors=[], notes=[])
    G = E[0].gcd(E[1]).gcd(E[2])
    out["degG"] = G.degree()
    if G.degree() <= 0:
        out["notes"].append("G trivial"); return out
    d0 = 2
    fz = fmpz_mod_poly_ctx(p)
    for f, m in G.factor()[1]:
        dg = f.degree()
        fm = f * pow(int(f.leading_coefficient()), -1, p)
        reasons = Counter(); npts = 0; flags = []
        if dg == 1:
            c0 = (-int(fm[0])) % p
            if c0 == 0 or (2 * c0 - 1) % p == 0:
                out["factors"].append(dict(deg=dg, mult=m, npts=0, reasons={"c=0" if c0 == 0 else "2c-1=0 (det)": 1}, flags=[])); continue
            K = fq_default_ctx(p, 1); cb = K(c0)
        else:
            K = fq_default_ctx(modulus=fz([int(x) for x in fm.coeffs()])); cb = K.gen()
        PK = fq_default_poly_ctx(K)
        def ev_ce(F, K=K, PK=PK, cb=cb):
            cs = {}
            for mm, v in F.to_dict().items():
                cs.setdefault(mm[2], []).append((mm[0], int(v)))
            co = [K(0)] * (max(cs) + 1)
            for j, l in cs.items():
                s = K(0)
                for i, v in l: s += K(v) * cb ** i
                co[j] = s
            return PK(co)
        h = None
        for kk in ((0, 1), (0, 2), (1, 2)):
            pol = ev_ce(Bp[kk])
            if pol.degree() >= 0:
                h = pol if h is None else h.gcd(pol)
        Kf, cbf, PKf = K, cb, PK
        if h is None or h.degree() <= 0:
            reasons["sin raiz eta comun (anulada por coef. lider / gcd trivial)"] += 1
        else:
            for fac, mu in h.factor()[1]:
                K, cb, PK = Kf, cbf, PKf
                if fac.degree() == 1 and fac.coeffs()[0] == 0:
                    reasons["eta=0"] += 1; continue
                if fac.degree() != 1:
                    if dg != 1:
                        reasons["eta en extension sobre F_p[c]/f (NO RESUELTO)"] += 1; flags.append("eta-ext-unresolved"); continue
                    K = fq_default_ctx(modulus=fz([int(str(x)) for x in fac.coeffs()]))
                    PK = fq_default_poly_ctx(K); cb = K(c0); eb = K.gen()
                    mult_pts = fac.degree()
                else:
                    eb = -fac.coeffs()[0] / fac.coeffs()[1]; mult_pts = 1
                pols = []
                for gi in g:
                    co = {}
                    for mm, v in gi.to_dict().items():
                        co[mm[1]] = co.get(mm[1], K(0)) + K(int(v)) * cb ** mm[0] * eb ** mm[2]
                    pols.append(PK([co.get(k, K(0)) for k in range(max(co) + 1)]))
                gx = pols[0].gcd(pols[1]).gcd(pols[2])
                if gx.degree() <= 0:
                    reasons["sin X comun (g_i incompatibles)"] += 1; continue
                if gx.degree() > 1:
                    reasons["gcd en X de grado %d (no separa)" % gx.degree()] += 1; flags.append("gx%d" % gx.degree()); continue
                Xb = -gx.coeffs()[0] / gx.coeffs()[1]
                Db = K(d0) * eb ** 4
                L = 6 * Db * cb - 3 * Db + 2 * Xb * cb + Xb + 32 * cb ** 3 - 16 * cb ** 2 - 8 * cb + 4
                bad = []
                if Xb == 0: bad.append("X=0")
                if L == 0: bad.append("L=0 (det)")
                if cb == 0: bad.append("c=0")
                if 2 * cb - 1 == 0: bad.append("2c-1=0")
                if bad:
                    reasons["punto con " + "+".join(bad)] += 1
                else:
                    npts += mult_pts
                    reasons["GENUINO"] += 1
                    if mu > 1: flags.append("mult(eta)=%d" % mu)
                    if jac3(K, gd_list, (cb, Xb, eb)) == 0: flags.append("Jacobiano=0")
        out["factors"].append(dict(deg=dg, mult=m, npts=npts, reasons=dict(reasons), flags=flags,
                                   coeffs=[int(x) for x in fm.coeffs()] if npts > 0 else None))
    gen = [f for f in out["factors"] if f["npts"] > 0]
    out["genuine_total"] = sum(f["deg"] * (f["npts"] if f["deg"] == 1 else 1) for f in gen)
    out["genuine_pattern"] = sorted(f["deg"] for f in gen)
    out["genuine_ok"] = all(f["mult"] == 1 and not f["flags"] and (f["npts"] == 1 or f["deg"] == 1) for f in gen)
    prod = nmod_poly([1], p)
    for f in gen: prod = prod * nmod_poly(f["coeffs"], p)
    out["genuine_poly"] = [int(x) for x in prod.coeffs()]
    out["genuine_poly_squarefree"] = bool(prod.gcd(prod.derivative()).degree() == 0)
    sp_ = {}
    for f in out["factors"]:
        if f["npts"] == 0:
            kk = "; ".join(sorted(f["reasons"])) or "(sin fibra)"
            sp_.setdefault(kk, []).append((f["deg"], f["mult"]))
    out["spurious_by_reason"] = sp_
    out["time"] = time.time() - t0
    return out


_D = {}
def _init(d): _D["d"] = d
def _w(p):
    try: return run_prime(p, _D["d"])
    except Exception as e:
        import traceback; return dict(p=p, error=traceback.format_exc()[-500:])


if __name__ == "__main__":
    import argparse, multiprocessing as mp
    ap = argparse.ArgumentParser()
    ap.add_argument("--nprimes", type=int, default=2)
    ap.add_argument("--workers", type=int, default=6)
    a = ap.parse_args()
    t0 = time.time()
    data, zrec = zlevel()
    print(json.dumps(zrec, default=str, indent=1), "%.1fs" % (time.time() - t0), flush=True)
    primes = B.make_primes(a.nprimes)
    with mp.Pool(a.workers, initializer=_init, initargs=(data,)) as pool:
        res = pool.map(_w, primes, chunksize=1)
    fn = os.path.join(HERE, "..", "data", "fibre_check_case5_n%d.json" % a.nprimes)
    json.dump(dict(z=zrec, res=res), open(fn, "w"), default=str)
    for r in res:
        if "error" in r: print("ERROR", r); continue
        print("p=%d degE=%s degG=%d total=%d patron=%s limpio=%s sqfree=%s t=%.0fs" % (r["p"], r["degE"], r["degG"], r["genuine_total"], r["genuine_pattern"], r["genuine_ok"], r["genuine_poly_squarefree"], r["time"]))
        print("   espurios:", r["spurious_by_reason"])
        print("   notas:", r["notes"])

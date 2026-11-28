"""
N_inv exacto y tipos de ciclo de Frobenius (Dedekind) para AL6ab5a7b [Q1=P1, s=0].
Sistema 3x3 en (c, X, eta) tras eliminar el bloque lineal 4x4 (adjunta de M):
  det = det M ; v = adj(M) r / det ; P_k = b_k det + A_k . adj(M) r  (p = P/det)
  G1 = P2 - a2 lam^3 det                      (multiplicador: det)
  G2 = a1 lam P3 - a3 P1                      (= det * G2 original; mult. det)
  G3 = X P1^2 - a1^2 lam^7 det^2              (mult. det^2)
con lam = eta^3, D = d0 eta^4, r = (0,0,0,a4 lam^2).
Espurios: det=0 (c=0, X=0, 2c-1=0, factor lineal), eta=0.
Forma lineal l = c + r1 X + r2 eta; eliminante via resultantes mod p.
"""
import sympy as sp, json, sys, time, random, pickle, os
from math import gcd

def build():
    c, K, X, D, bt, gt, pt, q, u = sp.symbols("c K X D bt gt pt q u")
    E = 2 * c * u
    T = u**2 + K * u + D
    beta = K * bt; gamma = K * gt; p = K * pt
    Asc = (4 * E**2 - T**2) * (4 - u**2) + 16 * u * T * E
    Bsc = 4 * T * E * (4 - u**2) - 4 * u * (4 * E**2 - T**2)
    du_sc = ((4 * E**2 - T**2) + 4 * beta * T * E) * E
    dv_sc = (beta * (T**2 - 4 * E**2) + 4 * T * E) * E
    dw_sc = T**3 + (gamma - 2 * beta) * T**2 * E + 4 * gamma * E**3
    gx0 = (c * K / 2) * (u**2 + 4) + c * u**3
    gy0 = (-c * D / 4 - c**2) * (u**2 + 4) - 2 * c * u**2
    gz0 = c**2 * (u**2 + 4)
    H = sp.expand(E * (c * Asc * p + c * Bsc * q) + du_sc * gx0 + dv_sc * gy0 + dw_sc * gz0)
    poly_u = sp.Poly(H, u)
    lin_vars = (bt, gt, pt, q)
    b = {}; A = {}
    for k in range(1, 8):
        ck = sp.expand(poly_u.nth(k) / (-(c**2)))
        if k % 2 == 1:
            ck = sp.cancel(ck / K)
        pk = sp.Poly(sp.expand(ck), K)
        ckX = sp.expand(sum(pk.nth(2 * m) * X**m for m in range(pk.degree() // 2 + 1)))
        A[k] = [sp.expand(sp.diff(ckX, v)) for v in lin_vars]
        b[k] = sp.expand(ckX.subs({v: 0 for v in lin_vars}))
    return c, X, D, b, A

def system(a4, a3, a2, a1, d0):
    c, X, D, b, A = build()
    eta = sp.Symbol("eta")
    sub = {D: d0 * eta**4}
    M = sp.Matrix([A[k] for k in (7, 6, 5, 4)]).subs(sub)
    lam = eta**3
    r = sp.Matrix([-b[7].subs(sub), -b[6].subs(sub), -b[5].subs(sub), a4 * lam**2 - b[4].subs(sub)])
    adj = M.adjugate()
    det = sp.expand(M.det())
    w = adj * r
    def P(k):
        bk = b[k].subs(sub)
        return sp.expand(bk * det + sum(A[k][j].subs(sub) * w[j] for j in range(4)))
    P3, P2, P1 = P(3), P(2), P(1)
    G1 = sp.expand(P2 - a2 * lam**3 * det)
    G2 = sp.expand(a1 * lam * P3 - a3 * P1)
    G3 = sp.expand(X * P1**2 - a1**2 * lam**7 * det**2)
    return c, X, eta, det, [G1, G2, G3]


# ---------------------------------------------------------------------------
# Parte 2: eliminacion exacta (Z) + trabajo mod p
# ---------------------------------------------------------------------------
from flint import (fmpz_mpoly_ctx, nmod_mpoly_ctx, nmod_poly,
                   fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx)


def base_random(seed):
    rng = random.Random(seed)
    while True:
        a = [rng.choice([-1, 1]) * rng.randint(1, 6) for _ in range(5)]
        if a[4] != 0:
            return tuple(sp.Integer(x) for x in a)


def base_from_z0(seed):
    """Punto base racional con solucion racional conocida z0=(c0,X0,eta0=1):
    a3 = K0 p3t, a2 = p2, a1 = K0 p1t con K0 = sqrt(X0) racional."""
    rng = random.Random(seed)
    c, X, D, b, A = build()
    c0 = sp.Rational(rng.randint(2, 7), rng.randint(2, 5))
    K0 = sp.Rational(rng.randint(1, 5), rng.randint(1, 3))
    d0 = sp.Rational(rng.randint(1, 6), rng.randint(1, 3))
    a4 = sp.Rational(rng.randint(1, 6), rng.randint(1, 3))
    sub = {c: c0, X: K0**2, D: d0}
    M = sp.Matrix([[sp.sympify(e).subs(sub) for e in A[k]] for k in (7, 6, 5, 4)])
    r = sp.Matrix([-b[7].subs(sub), -b[6].subs(sub), -b[5].subs(sub), a4 - b[4].subs(sub)])
    v = M.LUsolve(r)
    pk = {k: b[k].subs(sub) + sum(A[k][j].subs(sub) * v[j] for j in range(4)) for k in (3, 2, 1)}
    return (a4, K0 * pk[3], pk[2], K0 * pk[1], d0), (c0, K0**2)


def prepare(params):
    info = {}
    c, X, eta, det, Gs = system(*params)
    Gc = []
    for G in Gs:
        pl = sp.Poly(G, c, X, eta)
        den = sp.ilcm(*[sp.Rational(co).q for co in pl.coeffs()])
        Gc.append(sp.expand(G * den))
    red = []; mult = []
    for G in Gc:
        g = 1; mm = []
        for fac, m in sp.factor_list(G)[1]:
            if fac.is_number:
                continue
            if fac in (c, X, eta) or (len(fac.free_symbols) == 1 and sp.Poly(fac, c, X, eta).total_degree() == 1):
                mm.append((str(fac), m)); continue
            g *= fac ** m
        red.append(sp.expand(g)); mult.append(mm)
    info["multiplied_factors"] = mult
    info["det"] = str(sp.factor(det))
    ctx = fmpz_mpoly_ctx.get(("c", "X", "eta"), "lex")
    g = [ctx.from_dict({m: int(co) for m, co in sp.Poly(x, c, X, eta).terms()}) for x in red]
    info["deg_g"] = [list(x.degrees()) for x in g]
    R = {(0, 1): g[0].resultant(g[1], "X"), (0, 2): g[0].resultant(g[2], "X"),
         (1, 2): g[1].resultant(g[2], "X")}
    info["deg_R"] = {str(k): list(v.degrees()) for k, v in R.items()}
    facs = {}
    for k, v in R.items():
        facs[k] = [(f, m) for f, m in v.factor()[1] if sum(f.degrees()) > 1]

    def key(f): return tuple(sorted((m, int(v)) for m, v in f.to_dict().items()))
    common = set(key(f) for f, m in facs[(0, 1)])
    for k in facs:
        common &= set(key(f) for f, m in facs[k])
    info["spurious_common_factor_degrees"] = [list(f.degrees()) for f, m in facs[(0, 1)] if key(f) in common]
    Bs = {}
    for k, fl in facs.items():
        sel = [f for f, m in fl if key(f) not in common]
        Bs[k] = [{m: int(v) for m, v in f.to_dict().items()} for f in sel]
        info["B%d%d_factor_degrees" % (k[0] + 1, k[1] + 1)] = [list(f.degrees()) for f in sel]
    d0 = sp.Rational(params[4])
    data = dict(g=[{m: int(v) for m, v in x.to_dict().items()} for x in g], B=Bs, d0=(int(d0.p), int(d0.q)))
    return data, info


def prod_ctx(ctx, lst):
    r = ctx.from_dict({(0, 0, 0): 1})
    for f in lst:
        r *= f
    return r


def univ(E, p):
    n = E.degrees()[0]
    d = E.to_dict()
    return nmod_poly([int(d.get((k, 0, 0), 0)) for k in range(n + 1)], p)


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
    if G.degree() <= 0:
        return out
    d0m = (data["d0"][0] * pow(data["d0"][1], -1, p)) % p
    fz = fmpz_mod_poly_ctx(p)
    for f, m in G.factor()[1]:
        dg = f.degree()
        fm = f * pow(int(f.leading_coefficient()), -1, p)
        if dg == 1:
            c0 = (-int(fm[0])) % p
            if c0 == 0 or (2 * c0 - 1) % p == 0:
                out["spurious"].append((dg, m, "c=0 o 2c=1")); continue
            K = fq_default_ctx(p, 1); cb = K(c0)
        else:
            K = fq_default_ctx(modulus=fz([int(x) for x in fm.coeffs()])); cb = K.gen()
        PK = fq_default_poly_ctx(K)

        def ev_ce(F):
            cs = {}
            for mm, v in F.to_dict().items():
                cs.setdefault(mm[2], []).append((mm[0], int(v)))
            co = [K(0)] * (max(cs) + 1)
            for j, l in cs.items():
                s = K(0)
                for i, v in l:
                    s += K(v) * cb ** i
                co[j] = s
            return PK(co)
        h = ev_ce(B[(0, 1)]).gcd(ev_ce(B[(0, 2)])).gcd(ev_ce(B[(1, 2)]))
        Kf, cbf, PKf = K, cb, PK
        npts = 0; flags = []; unres = False
        for fac, mu in h.factor()[1]:
            if fac.degree() == 1 and fac.coeffs()[0] == 0:
                continue
            K, cb, PK = Kf, cbf, PKf
            if fac.degree() != 1:
                if dg != 1:
                    unres = True; continue
                # c en F_p y eta en una extension: construir F_{p^deg}
                K = fq_default_ctx(modulus=fz([int(str(x)) for x in fac.coeffs()]))
                PK = fq_default_poly_ctx(K)
                cb = K(c0)
                eb = K.gen() if fac.degree() > 1 else None
                eb = eb if fac.coeffs()[-1] == 1 else eb
            else:
                eb = -fac.coeffs()[0] / fac.coeffs()[1]
            pols = []
            for gi in g:
                co = {}
                for mm, v in gi.to_dict().items():
                    co[mm[1]] = co.get(mm[1], K(0)) + K(int(v)) * cb ** mm[0] * eb ** mm[2]
                pols.append(PK([co.get(k, K(0)) for k in range(max(co) + 1)]))
            gx = pols[0].gcd(pols[1]).gcd(pols[2])
            if gx.degree() >= 1 and (gx.degree() > 1 or mu > 1):
                flags.append("multi(gx=%d,mu=%d)" % (gx.degree(), mu))
            if gx.degree() == 1:
                Xb = -gx.coeffs()[0] / gx.coeffs()[1]
                Db = K(d0m) * eb ** 4
                L = 6 * Db * cb - 3 * Db + 2 * Xb * cb + Xb + 32 * cb ** 3 - 16 * cb ** 2 - 8 * cb + 4
                if Xb == 0 or L == 0:
                    flags.append("degenerate(X0=%s,L0=%s)" % (Xb == 0, L == 0))
                else:
                    npts += fac.degree() if dg == 1 else 1
        if unres:
            out["unresolved"].append((dg, m))
        if npts >= 1:
            out["genuine"].append(dict(deg=dg, mult=m, npts=npts, flags=flags,
                                       coeffs=[int(x) for x in fm.coeffs()]))
        else:
            out["spurious"].append((dg, m, flags))
    out["time"] = time.time() - t0
    return out


# ---------------------------------------------------------------------------
# Parte 3: CRT, factorizacion sobre Q y patrones de Dedekind
# ---------------------------------------------------------------------------
def ratrec(r, M):
    """Reconstruccion racional r = n/d mod M con |n|,d <= sqrt(M/2)."""
    from math import isqrt
    bound = isqrt(M // 2)
    r0, r1 = M, r % M
    s0, s1 = 0, 1
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        s0, s1 = s1, s0 - q * s1
    if s1 == 0 or abs(s1) > bound:
        return None
    if s1 < 0:
        r1, s1 = -r1, -s1
    return (r1, s1)


def make_primes(n, start=(1 << 62)):
    from sympy import prevprime
    out, q = [], start
    while len(out) < n:
        q = prevprime(q)
        out.append(int(q))
    return out


_DATA = {}


def _init(data):
    _DATA["d"] = data


def _work(p):
    try:
        return run_prime(p, _DATA["d"])
    except Exception as e:
        return dict(p=p, error=repr(e))


def summarize(o):
    tot = sum(x["deg"] * (x["npts"] if x["deg"] == 1 else 1) for x in o["genuine"])
    clean = all(x["mult"] == 1 and not any(f.startswith("multi") for f in x["flags"]) and
                (x["npts"] == 1 or x["deg"] == 1) for x in o["genuine"])
    pat = sorted(x["deg"] for x in o["genuine"])
    return tot, clean, pat


def cycle_parity(pat):
    return sum(d - 1 for d in pat) % 2


def analyze_patterns(pats, N):
    from sympy import isprime
    cert = dict(irreducible=[], qcycle=[], odd=[])
    for (p, pat) in pats:
        if len(pat) == 1 and pat[0] == N:
            cert["irreducible"].append(p)
        for d in pat:
            if isprime(d) and N / 2 < d < N - 2:
                cert["qcycle"].append((p, d, pat))
                break
        if cycle_parity(pat) == 1:
            cert["odd"].append(p)
    return cert


def main():
    import argparse
    import multiprocessing as mp
    import json
    import math
    from collections import Counter
    from flint import fmpz_poly
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", default="r1")
    ap.add_argument("--nprimes", type=int, default=60)
    ap.add_argument("--workers", type=int, default=10)
    ap.add_argument("--small", type=int, default=3000)
    a = ap.parse_args()
    here = os.path.dirname(os.path.abspath(__file__))
    os.makedirs(os.path.join(here, "data"), exist_ok=True)
    z0 = None
    if a.base == "r1":
        params = base_random(1)
    elif a.base == "r2":
        params = base_random(7)
    else:
        params, z0 = base_from_z0(12)
    print("punto base (a4,a3,a2,a1,d0) =", tuple(str(x) for x in params), "z0(c,X)=", z0, flush=True)
    t0 = time.time()
    data, info = prepare(params)
    print("prepare: %.1fs" % (time.time() - t0))
    print(json.dumps(info, default=str), flush=True)
    primes = make_primes(a.nprimes)
    with mp.Pool(a.workers, initializer=_init, initargs=(data,)) as pool:
        res = pool.map(_work, primes, chunksize=1)
    print("primos procesados: %d (%.1fs)" % (len(res), time.time() - t0), flush=True)
    errs = [r for r in res if "error" in r]
    if errs:
        print("ERRORES:", errs[:2])
    res = [r for r in res if "error" not in r]
    tots = Counter(summarize(r)[0] for r in res)
    N_gen = tots.most_common(1)[0][0]
    print("grados genuinos totales por primo (hist):", dict(tots), " -> modal", N_gen)
    good = [r for r in res if summarize(r)[0] == N_gen and summarize(r)[1]]
    print("primos buenos:", len(good))
    out = dict(base=[str(x) for x in params], z0=[str(x) for x in z0] if z0 else None,
               info=info, N_genuine_total=N_gen, primes={},
               linear_form="c (separa: un unico (eta,X) por raiz c, comprobado por primo)")
    for r in res:
        tot, clean, pat = summarize(r)
        out["primes"][str(r["p"])] = dict(total=tot, clean=clean, pattern_total=pat, degE=r["degE"],
                                          degG=r["degG"], spurious=[(d, m) for d, m, f in r["spurious"]],
                                          unresolved=r["unresolved"])
    polys = []
    for r in good:
        pol = nmod_poly([1], r["p"])
        for x in r["genuine"]:
            pol = pol * nmod_poly(x["coeffs"], r["p"])
        if pol.degree() != N_gen:
            continue
        polys.append((r["p"], [int(c) for c in pol.coeffs()]))
    print("polinomios genuinos mod p disponibles:", len(polys), flush=True)
    M = 1
    resid = [0] * (N_gen + 1)
    nuse = len(polys) - 3
    for p, co in polys[:nuse]:
        for i in range(N_gen + 1):
            t = ((co[i] - resid[i]) * pow(M, -1, p)) % p
            resid[i] += M * t
        M *= p
    rec = [ratrec(v, M) for v in resid]
    if any(x is None for x in rec):
        print("RECONSTRUCCION RACIONAL FALLA con %d primos (%d bits)" % (nuse, M.bit_length()))
        out["crt"] = "failed"
    else:
        den = 1
        for n, d in rec:
            den = den * d // math.gcd(den, d)
        icoef = [n * (den // d) for n, d in rec]
        print("reconstruido con %d primos (%d bits); den bits=%d; max coef bits=%d" %
              (nuse, M.bit_length(), den.bit_length(), max(abs(x) for x in icoef).bit_length()), flush=True)
        ok = True
        for p, co in polys[nuse:]:
            red = [(n * pow(d, -1, p)) % p for n, d in rec]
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
            if z0 is not None:
                c0 = sp.Rational(z0[0])
                for f, m in facs:
                    val = sum(int(co) * c0 ** i for i, co in enumerate(f.coeffs()))
                    if val == 0:
                        print("z0 vive en el factor Q de grado", f.degree())
                        out["z0_factor_degree"] = f.degree()
            from sympy import primerange
            extra = list(primerange(10 ** 6, 10 ** 6 + 40 * a.small))[:a.small]
            for f, m in facs:
                N = f.degree()
                cs = [int(x) for x in f.coeffs()]
                lc = cs[-1]
                pats = []
                for p in [int(r["p"]) for r in good] + extra:
                    if lc % p == 0:
                        continue
                    fp = nmod_poly(cs, p)
                    if fp.gcd(fp.derivative()).degree() > 0:
                        continue
                    pats.append((p, sorted(g.degree() for g, mm in fp.factor()[1])))
                cert = analyze_patterns(pats, N) if N > 4 else dict(irreducible=[], qcycle=[], odd=[])
                dist = Counter(tuple(pt) for _, pt in pats)
                odd1 = [(p, pt) for p, pt in pats if cycle_parity(pt) == 1]
                print("\nfactor Q de grado %d: primos usables=%d, irreducibles en %d, q-ciclo en %d, impares en %d" %
                      (N, len(pats), len(cert["irreducible"]), len(cert["qcycle"]), len(odd1)), flush=True)
                for p, d, pt in cert["qcycle"][:3]:
                    print("   q-ciclo q=%d en p=%d patron=%s" % (d, p, pt))
                for p in cert["irreducible"][:2]:
                    print("   irreducible mod p=%d" % p)
                for p, pt in odd1[:2]:
                    print("   permutacion impar en p=%d patron=%s" % (p, pt))
                print("   patrones mas frecuentes:", [(list(k), v) for k, v in dist.most_common(8)])
                out["Q_factors"][str(N)] = dict(
                    coeff_bits=max(abs(x) for x in cs).bit_length(), n_primes=len(pats),
                    n_irreducible=len(cert["irreducible"]), irreducible_primes=cert["irreducible"][:5],
                    qcycle=[(p, d, pt) for p, d, pt in cert["qcycle"][:5]], n_qcycle=len(cert["qcycle"]),
                    n_odd=len(odd1), odd_examples=odd1[:5],
                    top_patterns=[(list(k), v) for k, v in dist.most_common(15)],
                    patterns_first200=[(p, pt) for p, pt in pats[:200]])
    with open(os.path.join(here, "data", "al6ab5a7b_dedekind_%s.json" % a.base), "w") as fh:
        json.dump(out, fh, default=str)
    print("total %.1fs" % (time.time() - t0))


if __name__ == "__main__":
    main()

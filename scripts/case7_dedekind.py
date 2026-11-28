"""
Grado EXACTO de la fibra inversa Bring-Jerrard del Caso 7 (AL6ab7aa) y su
grupo de Galois (certificados de Dedekind).

Sistema (extraido literalmente de octic_bj_monodromy.py, F_exprs):
  mu = -a0 A^2 lam^4 / (4 B^3)           (equivale a p_0 = a0 lam^4)
  F1 = p_4  - a4 lam^2
  F2 = p_2  - a2 lam^3
  F3 = a1 lam p_3t - a3 p_1t
  F4 = X p_1t^2 - a1^2 lam^7
en las incognitas (X, A, B, lam).  G_i = numerador de F_i (denominadores
A^3 B^2 (A+4)^2, A^3 B^2 (A+4)^3, A^3 B^2 (A+4)^3, A^6 B^2 (A+4)^6).
Lugar espurio (is_valid_root del script): A=0, A=-4, B=0, lam=0,
1 - A mu = 0 (c = infinito), p_1t = 0.
"""
import sys, os, time, json, random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import sympy as sp

X, A, B, lam = sp.symbols("X A B lam")
a4s, a3s, a2s, a1s, a0s = sp.symbols("a4 a3 a2 a1 a0")
VARS = (X, A, B, lam)


def build_generic():
    """Devuelve p_exprs (en X,A,B,mu), F_exprs del script y G_i (numeradores)."""
    import io, contextlib
    from octic_bj_monodromy import build_mu_rational_system
    with contextlib.redirect_stdout(io.StringIO()):
        Xs, As, Bs, mu, p = build_mu_rational_system()
    assert (Xs, As, Bs) == (X, A, B)
    ms = -a0s * A**2 * lam**4 / (4 * B**3)
    F = [p[4].subs(mu, ms) - a4s * lam**2,
         p[2].subs(mu, ms) - a2s * lam**3,
         a1s * lam * p[3].subs(mu, ms) - a3s * p[1].subs(mu, ms),
         X * p[1].subs(mu, ms)**2 - a1s**2 * lam**7]
    G, dens = [], []
    for f in F:
        n, d = sp.fraction(sp.together(f))
        G.append(sp.expand(n)); dens.append(sp.factor(d))
    return mu, p, F, G, dens


# ---------------------------------------------------------------------------
# Puntos base
# ---------------------------------------------------------------------------
def base_from_z0(seed, gen=None):
    """Base racional con solucion racional conocida z0 = (K0^2, A0, B0, lam=1):
    a4 = p4, a3 = K0 p3t, a2 = p2, a1 = K0 p1t, a0 = p0 en (X0, A0, B0, mu0)
    (misma receta que el punto base de octic_bj_monodromy.py, pero exacta)."""
    rng = random.Random(seed)
    mu, p, F, G, dens = gen if gen else build_generic()
    K0 = sp.Rational(rng.randint(1, 5), rng.randint(1, 3))
    A0 = sp.Rational(rng.randint(1, 7), rng.randint(1, 4))
    B0 = sp.Rational(rng.randint(1, 7), rng.randint(1, 4))
    mu0 = sp.Rational(rng.randint(1, 5), rng.randint(2, 7))
    s0 = {X: K0**2, A: A0, B: B0, mu: mu0}
    params = (p[4].subs(s0), K0 * p[3].subs(s0), p[2].subs(s0), K0 * p[1].subs(s0), p[0].subs(s0))
    return tuple(sp.Rational(x) for x in params), (K0**2, A0, B0, sp.Integer(1)), mu0


def base_random(seed):
    rng = random.Random(seed)
    return tuple(sp.Integer(rng.choice([-1, 1]) * rng.randint(1, 9)) for _ in range(5))


# ---------------------------------------------------------------------------
# Validacion (paso 2)
# ---------------------------------------------------------------------------
def validate(gen, params, z0, mu0):
    mu, p, F, G, dens = gen
    out = {}
    sub_a = dict(zip((a4s, a3s, a2s, a1s, a0s), params))
    zsub = dict(zip(VARS, z0))
    out["F_script_at_z0"] = [str(sp.simplify(f.subs(sub_a).subs(zsub))) for f in F]
    out["G_at_z0"] = [str(sp.expand(g.subs(sub_a).subs(zsub))) for g in G]
    out["mu_sub_at_z0_equals_mu0"] = bool(
        sp.simplify((-sub_a[a0s] * z0[1]**2 * z0[3]**4 / (4 * z0[2]**3)) - mu0) == 0)
    out["G_minus_den_F_is_zero"] = [bool(sp.cancel(G[i] - dens[i] * F[i]) == 0) for i in range(4)]
    out["denominators"] = [str(d) for d in dens]
    fn = sp.lambdify(VARS + (a4s, a3s, a2s, a1s, a0s), F, modules=[])
    out["script_lambdify_residual"] = [str(v) for v in fn(*(list(z0) + list(params)))]
    return out


# ---------------------------------------------------------------------------
# Preparacion sobre Z
# ---------------------------------------------------------------------------
from flint import (fmpz_mpoly_ctx, nmod_mpoly_ctx, nmod_poly, fmpz_poly,
                   fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx)

VN = ("X", "A", "B", "lam")


def prepare(gen, params):
    mu, p, F, G, dens = gen
    sub_a = dict(zip((a4s, a3s, a2s, a1s, a0s), params))
    ctx = fmpz_mpoly_ctx.get(VN, "lex")
    g = []
    for gi in G:
        q = sp.Poly(sp.expand(gi.subs(sub_a)), *VARS)
        den = sp.ilcm(*[sp.Rational(c).q for c in q.coeffs()])
        num = sp.igcd(*[int(sp.Rational(c) * den) for c in q.coeffs()])
        g.append(ctx.from_dict({m: int(sp.Rational(c) * den / num) for m, c in q.terms()}))
    info = dict(deg_G=[list(x.degrees()) for x in g],
                G_factor_degrees=[[(list(f.degrees()), m) for f, m in x.factor()[1]] for x in g])
    S, removed = {}, {}
    for j in (1, 2, 3):
        R = g[0].resultant(g[j], "X")
        keep, rem = [], []
        for f, m in R.factor()[1]:
            if len(f) == 1 or str(f) == "A + 4":
                rem.append((str(f), m))
            else:
                keep.append((f, m))
        assert len(keep) == 1 and keep[0][1] == 1, [(str(f)[:40], m) for f, m in keep]
        S["1%d" % (j + 1)] = keep[0][0]
        removed["Res_X(G1,G%d)" % (j + 1)] = rem
    info["S_degrees(X,A,B,lam)"] = {k: list(v.degrees()) for k, v in S.items()}
    info["level1_removed_factors"] = removed
    data = dict(g=[{m: int(v) for m, v in x.to_dict().items()} for x in g],
                S={k: {m: int(c) for m, c in v.to_dict().items()} for k, v in S.items()},
                a0=(int(sp.Rational(params[4]).p), int(sp.Rational(params[4]).q)))
    return data, info


# ---------------------------------------------------------------------------
# Trabajo mod p
# ---------------------------------------------------------------------------
def group_eval(F, K, outvar, vals):
    """F: dict {(eX,eA,eB,elam): int}.  vals: idx -> elemento de K para las
    variables fijadas; si A (idx 1) no esta en vals, A = K.gen() (listas).
    Devuelve los coeficientes (en K) del polinomio en la variable outvar."""
    grp = {}
    for m, c in F.items():
        key = tuple(m[i] for i in range(4) if i != 1)
        d = grp.setdefault(key, {})
        d[m[1]] = d.get(m[1], 0) + c
    others = [i for i in range(4) if i != 1]
    pw = {}

    def power(i, e):
        if (i, e) not in pw:
            pw[(i, e)] = vals[i] ** e
        return pw[(i, e)]
    res = {}
    for key, al in grp.items():
        if 1 in vals:
            s = K(0)
            for e, c in al.items():
                s += K(c) * power(1, e)
        else:
            n = max(al)
            s = K([al.get(e, 0) for e in range(n + 1)])
        for i, e in zip(others, key):
            if i != outvar and e:
                s *= power(i, e)
        d = key[others.index(outvar)]
        res[d] = res.get(d, K(0)) + s
    n = max(res)
    return [res.get(d, K(0)) for d in range(n + 1)]


def ab_to_4(d):
    return {(0, m[0], 0, m[1]): v for m, v in d.items()}


def _points_over_lam(Kf, PK, vals, Ael, lv, mlt, data_p):
    """Dado (A, lam) en K, busca B y X y clasifica. Devuelve (npts, flags)."""
    flags = []; npts = 0
    a0 = Kf(data_p["a0"])
    v2 = dict(vals); v2[1] = Ael; v2[3] = lv
    hb = None
    for Sd in data_p["S"]:
        pol = PK(group_eval(Sd, Kf, 2, v2))
        hb = pol if hb is None else hb.gcd(pol)
    if hb.degree() <= 0:
        return 0, flags
    for fb, mb in hb.factor()[1]:
        if fb.degree() != 1:
            flags.append("B-ext(deg %d)" % fb.degree()); continue
        bv = -fb.coeffs()[0] / fb.coeffs()[1]
        v3 = dict(v2); v3[2] = bv
        hx = None
        for gd in data_p["g"]:
            pol = PK(group_eval(gd, Kf, 0, v3))
            hx = pol if hx is None else hx.gcd(pol)
        if hx.degree() <= 0:
            continue
        for fx, mx in hx.factor()[1]:
            if fx.degree() != 1:
                flags.append("X-ext(deg %d)" % fx.degree()); continue
            xv = -fx.coeffs()[0] / fx.coeffs()[1]
            bad = []
            if Ael == 0: bad.append("A=0")
            if Ael + 4 == 0: bad.append("A=-4")
            if bv == 0: bad.append("B=0")
            if xv == 0: bad.append("X=0")
            if 4 * bv ** 3 + a0 * Ael ** 3 * lv ** 4 == 0: bad.append("1-A*mu=0")
            for gd in data_p["g"]:
                s = Kf(0)
                for m, c in gd.items():
                    s += Kf(c) * xv ** m[0] * Ael ** m[1] * bv ** m[2] * lv ** m[3]
                if s != 0:
                    bad.append("G!=0")
            if bad:
                flags.append("degenerate(%s)" % ",".join(bad))
            else:
                npts += 1
                if jac_det(Kf, data_p, (xv, Ael, bv, lv)) == 0:
                    flags.append("singular(Jacobiano=0)")
                if mlt > 1 or mb > 1 or mx > 1:
                    flags.append("mult(lam=%d,B=%d,X=%d)" % (mlt, mb, mx))
    return npts, flags


def jac_det(Kf, data_p, pt):
    J = []
    for gd in data_p["g"]:
        row = []
        for v in range(4):
            s = Kf(0)
            for m, c in gd.items():
                if m[v] == 0:
                    continue
                t = Kf(c * m[v])
                for w in range(4):
                    e = m[w] - (1 if w == v else 0)
                    if e:
                        t *= pt[w] ** e
                s += t
            row.append(s)
        J.append(row)
    det = Kf(1)
    for c in range(4):
        piv = next((r for r in range(c, 4) if J[r][c] != 0), None)
        if piv is None:
            return Kf(0)
        if piv != c:
            J[c], J[piv] = J[piv], J[c]; det = -det
        det *= J[c][c]
        inv = J[c][c].inverse()
        for r in range(c + 1, 4):
            f = J[r][c] * inv
            for k in range(c, 4):
                J[r][k] -= f * J[c][k]
    return det


def check_A(Kf, Aval, data_p, PK):
    """Para A en K (Aval=None -> A = generador de K) enumera los puntos
    (X, A, B, lam) del sistema y clasifica genuinos/degenerados.
    Si A esta en F_p y lam vive en una extension F_p[t]/(fac), se construye
    esa extension (los e puntos conjugados cuentan e)."""
    vals = {} if Aval is None else {1: Aval}
    Ael = Kf.gen() if Aval is None else Aval
    h = None
    for T in data_p["Tfull"]:
        pol = PK(group_eval(T, Kf, 3, vals))
        h = pol if h is None else h.gcd(pol)
    flags = []; npts = 0
    if h.degree() <= 0:
        return 0, ["no-lam"]
    for fac, mlt in h.factor()[1]:
        if fac.degree() != 1:
            if Aval is not None:
                p = data_p["p"]
                fz = fmpz_mod_poly_ctx(p)
                cs = [int(str(c)) for c in fac.coeffs()]
                K2 = fq_default_ctx(modulus=fz(cs))
                PK2 = fq_default_poly_ctx(K2)
                A2 = K2(int(str(Aval)))
                n2, f2 = _points_over_lam(K2, PK2, {1: A2}, A2, K2.gen(), mlt, data_p)
                flags += ["lam-ext%d:" % fac.degree() + x for x in f2]
                if n2:
                    flags.append("lam-ext(deg %d) genuino x%d" % (fac.degree(), n2))
                npts += n2 * fac.degree()
            else:
                flags.append("lam-ext(deg %d) SIN RESOLVER" % fac.degree())
            continue
        lv = -fac.coeffs()[0] / fac.coeffs()[1]
        if lv == 0:
            continue
        n1, f1 = _points_over_lam(Kf, PK, vals, Ael, lv, mlt, data_p)
        npts += n1; flags += f1
    return npts, flags


def run_prime(p, data, triples=None, want_degs=None):
    t0 = time.time()
    c4 = nmod_mpoly_ctx.get(VN, p, "lex")
    c2 = nmod_mpoly_ctx.get(("A", "lam"), p, "lex")
    S = {k: c4.from_dict({m: v % p for m, v in d.items()}) for k, d in data["S"].items()}
    pairs = (("12", "13"), ("12", "14"), ("13", "14"))
    Tf, Tfull, Aonly = [], [], set()
    for a, b in pairs:
        T = S[a].resultant(S[b], "B")
        T2 = c2.from_dict({(m[1], m[3]): v for m, v in T.to_dict().items()})
        big = []
        full = c2.from_dict({(0, 0): 1})
        for f, m in T2.factor()[1]:
            dA, dl = f.degrees()
            if dl == 0:
                dd = f.to_dict()
                Aonly.add((-int(dd.get((0, 0), 0)) * pow(int(dd[(1, 0)]), -1, p)) % p)
            if dA > 0 and dl > 0:
                big.append(f)
            if dA > 0:
                full *= f ** m
        Tf.append(big)
        Tfull.append({(m[0], m[1]): int(v) for m, v in full.to_dict().items()})
    out = dict(p=p, Tfactor_degrees=[[list(f.degrees()) for f in L] for L in Tf], Aonly=sorted(Aonly))

    def uni(U):
        d = U.to_dict(); n = max(m[0] for m in d)
        return nmod_poly([int(d.get((i, 0), 0)) for i in range(n + 1)], p)
    if want_degs is not None:
        idx = []
        for L, wd in zip(Tf, want_degs):
            idx.append([n for n, f in enumerate(L) if list(f.degrees()) == list(wd)])
        triples = [(i, j, k) for i in idx[0] for j in idx[1] for k in idx[2]]
        out["fast_triples"] = triples
    if triples is None:
        triples = [(i, j, k) for i in range(len(Tf[0])) for j in range(len(Tf[1])) for k in range(len(Tf[2]))]
    Uab, Uac = {}, {}
    for (i, j, k) in triples:
        if (i, j) not in Uab:
            Uab[(i, j)] = uni(Tf[0][i].resultant(Tf[1][j], "lam"))
        if (i, k) not in Uac:
            Uac[(i, k)] = uni(Tf[0][i].resultant(Tf[2][k], "lam"))
    cand = {}
    out["triple_sqfree_deg"] = {}
    for (i, j, k) in triples:
        gg = Uab[(i, j)].gcd(Uac[(i, k)])
        if gg.degree() <= 0:
            out["triple_sqfree_deg"][str((i, j, k))] = 0; continue
        dd = gg.gcd(gg.derivative())
        sq = gg / dd if dd.degree() > 0 else gg
        out["triple_sqfree_deg"][str((i, j, k))] = sq.degree()
        for f, m in sq.factor()[1]:
            key = tuple(int(x) for x in f.coeffs())
            cand.setdefault(key, []).append((i, j, k))
    out["t_elim"] = time.time() - t0
    data_p = dict(Tfull=[ab_to_4(d) for d in Tfull],
                  S=[{m: v % p for m, v in d.items()} for d in data["S"].values()],
                  g=[{m: v % p for m, v in d.items()} for d in data["g"]],
                  a0=(data["a0"][0] * pow(data["a0"][1], -1, p)) % p, p=p)
    fz = fmpz_mod_poly_ctx(p)
    genuine, spurious = [], []
    for key, trs in cand.items():
        dg = len(key) - 1
        if dg == 1:
            Kf = fq_default_ctx(p, 1)
            Aval = Kf((-key[0] * pow(key[1], -1, p)) % p)
        else:
            Kf = fq_default_ctx(modulus=fz(list(key)))
            Aval = None
        PK = fq_default_poly_ctx(Kf)
        npts, flags = check_A(Kf, Aval, data_p, PK)
        rec = dict(deg=dg, npts=npts, flags=flags, triples=[list(t) for t in trs])
        if npts > 0:
            rec["coeffs"] = list(key); genuine.append(rec)
        else:
            spurious.append(rec)
    Kp = fq_default_ctx(p, 1); PKp = fq_default_poly_ctx(Kp)
    out["Aonly_check"] = []
    for c in sorted(Aonly):
        npts, flags = check_A(Kp, Kp(c), data_p, PKp)
        out["Aonly_check"].append((c, npts, flags))
        if npts > 0 and all([(-c) % p, 1] != r.get("coeffs") for r in genuine):
            genuine.append(dict(deg=1, npts=npts, flags=flags + ["Aonly"], coeffs=[(-c) % p, 1], triples=[]))
    out["genuine"] = genuine
    ss = {}
    for r in spurious:
        kk = "deg%d|%s" % (r["deg"], ";".join(sorted(set(r["flags"])))[:100])
        ss[kk] = ss.get(kk, 0) + 1
    out["spurious_summary"] = ss
    out["time"] = time.time() - t0
    return out


def summarize(o):
    tot = sum(x["deg"] * x["npts"] for x in o["genuine"])
    clean = all(x["npts"] == 1 and not any(f.startswith(("mult", "B-ext", "X-ext")) or "SIN RESOLVER" in f
                                           for f in x["flags"]) for x in o["genuine"])
    pat = sorted(x["deg"] for x in o["genuine"])
    return tot, clean, pat


# ---------------------------------------------------------------------------
# CRT, factorizacion sobre Q, Dedekind
# ---------------------------------------------------------------------------
def ratrec(r, M):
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
            cert["odd"].append((p, pat))
    return cert


_DATA = {}


def _init(data, wd):
    _DATA["d"] = data
    _DATA["wd"] = wd


def _work(p):
    try:
        return run_prime(p, _DATA["d"], want_degs=_DATA["wd"])
    except Exception:
        import traceback
        return dict(p=p, error=traceback.format_exc()[-600:])


def dedekind_block(cs, N, good_primes, extra, z0=None):
    from collections import Counter
    pats = []
    for p in list(good_primes) + list(extra):
        if cs[-1] % p == 0:
            continue
        fp = nmod_poly(cs, p)
        if fp.gcd(fp.derivative()).degree() > 0:
            continue
        pats.append((p, sorted(g.degree() for g, mm in fp.factor()[1])))
    cert = analyze_patterns(pats, N) if N > 4 else dict(irreducible=[], qcycle=[], odd=[])
    dist = Counter(tuple(pt) for _, pt in pats)
    return pats, cert, dist


def main():
    import argparse
    import multiprocessing as mp
    import math
    from collections import Counter
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", default="z0")
    ap.add_argument("--nprimes", type=int, default=12)
    ap.add_argument("--workers", type=int, default=11)
    ap.add_argument("--small", type=int, default=2000)
    ap.add_argument("--full", type=int, default=1, help="primos con todas las ternas de factores")
    ap.add_argument("--crt", type=int, default=1)
    ap.add_argument("--wd", default="", help="grados de la terna genuina, p.ej. 43,47;82,72;74,67")
    a = ap.parse_args()
    os.makedirs(os.path.join(HERE, "data"), exist_ok=True)
    t0 = time.time()
    gen = build_generic()
    z0 = mu0 = None
    if a.base.startswith("z0"):
        seed = int(a.base[2:] or 12)
        params, z0, mu0 = base_from_z0(seed, gen)
    else:
        params = base_random(int(a.base[1:]))
    print("base (a4,a3,a2,a1,a0) =", [str(x) for x in params], " z0 =", z0, " mu0 =", mu0, flush=True)
    val = validate(gen, params, z0, mu0) if z0 is not None else None
    if val is not None:
        print("validacion:", json.dumps(val), flush=True)
    data, info = prepare(gen, params)
    print("prepare:", json.dumps(info, default=str), "%.1fs" % (time.time() - t0), flush=True)
    primes = make_primes(a.nprimes)
    res = []
    with mp.Pool(max(1, min(a.workers, a.full)), initializer=_init, initargs=(data, None)) as pool:
        full_res = pool.map(_work, primes[:a.full], chunksize=1)
    for r in full_res:
        if "error" in r:
            print("ERROR", r); continue
        print("primo completo", r["p"], "Tfactors", r["Tfactor_degrees"], "ternas", r["triple_sqfree_deg"],
              "genuinos", [(x["deg"], x["npts"], x["triples"], x["flags"]) for x in r["genuine"]],
              "Aonly", r["Aonly_check"], "resumen", summarize(r), "%.0fs" % r["time"], flush=True)
        res.append(r)
    gtr = set()
    for r in res:
        for x in r["genuine"]:
            for t in x["triples"]:
                gtr.add(tuple(tuple(r["Tfactor_degrees"][n][t[n]]) for n in range(3)))
    print("ternas con genuinos (grados de factores):", gtr, flush=True)
    wd = list(gtr)[0] if len(gtr) == 1 else None
    if a.wd:
        wd = [tuple(int(x) for x in s.split(",")) for s in a.wd.split(";")]
        gtr = {tuple(wd)} if not gtr else gtr
    if len(primes) > a.full:
        with mp.Pool(a.workers, initializer=_init, initargs=(data, wd)) as pool:
            more = pool.map(_work, primes[a.full:], chunksize=1)
        for r in more:
            if "error" in r:
                print("ERROR", r["p"], r["error"]); continue
            res.append(r)
    print("primos procesados: %d (%.1fs)" % (len(res), time.time() - t0), flush=True)
    tots = Counter(summarize(r)[0] for r in res)
    N_gen = tots.most_common(1)[0][0]
    print("histograma grado genuino:", dict(tots), "-> modal", N_gen, flush=True)
    good = [r for r in res if summarize(r)[0] == N_gen and summarize(r)[1]]
    out = dict(base=[str(x) for x in params], z0=[str(x) for x in z0] if z0 else None,
               mu0=str(mu0) if mu0 is not None else None, validation=val, info=info,
               N_genuine_total=N_gen, genuine_triple_degrees=[list(map(list, t)) for t in gtr],
               separating_variable="A (cada raiz genuina da un unico (lam,B,X), comprobado por primo)",
               spurious_locus="A=0, A=-4, B=0, lam=0, X=0, 1-A*mu=0 (4B^3+a0 A^3 lam^4=0), G_i!=0",
               primes={})
    for r in res:
        tot, clean, pat = summarize(r)
        out["primes"][str(r["p"])] = dict(total=tot, clean=clean, pattern=pat, Tfactor_degrees=r["Tfactor_degrees"],
                                          triple_sqfree_deg=r["triple_sqfree_deg"], Aonly_check=r["Aonly_check"],
                                          spurious_summary=r["spurious_summary"],
                                          flags=[x["flags"] for x in r["genuine"] if x["flags"]], time=r["time"])
        print("  p=%d total=%d limpio=%s patron=%s (%.0fs)" % (r["p"], tot, clean, pat, r["time"]))
    if z0 is not None:
        hits = []
        for r in good:
            p = r["p"]
            A0 = int(sp.Rational(z0[1]).p) * pow(int(sp.Rational(z0[1]).q), -1, p) % p
            for x in r["genuine"]:
                if nmod_poly(x["coeffs"], p)(A0) == 0:
                    hits.append((p, x["deg"]))
        print("A0 de z0 raiz del eliminante genuino (primo, grado del factor):", hits, flush=True)
        out["z0_A_root_of_genuine"] = hits
    polys = []
    for r in good:
        pol = nmod_poly([1], r["p"])
        for x in r["genuine"]:
            pol = pol * nmod_poly(x["coeffs"], r["p"])
        if pol.degree() == N_gen:
            polys.append((r["p"], [int(c) for c in pol.coeffs()]))
    out["n_good_primes"] = len(polys)
    from sympy import primerange
    extra = list(primerange(10 ** 6, 10 ** 6 + 40 * a.small))[:a.small]
    if a.crt and len(polys) >= 4:
        M = 1; resid = [0] * (N_gen + 1); nuse = len(polys) - 3
        for p, co in polys[:nuse]:
            for i in range(N_gen + 1):
                t = ((co[i] - resid[i]) * pow(M, -1, p)) % p
                resid[i] += M * t
            M *= p
        rec = [ratrec(v, M) for v in resid]
        if any(x is None for x in rec):
            print("RECONSTRUCCION RACIONAL FALLA con %d primos (%d bits)" % (nuse, M.bit_length()), flush=True)
            out["crt"] = dict(ok=False, nprimes=nuse, bits=M.bit_length())
        else:
            den = 1
            for n, d in rec:
                den = den * d // math.gcd(den, d)
            icoef = [n * (den // d) for n, d in rec]
            ok = all([(n * pow(d, -1, p)) % p for n, d in rec] == co for p, co in polys[nuse:])
            print("reconstruido con %d primos; den bits=%d; coef bits=%d; verificacion primos reservados: %s"
                  % (nuse, den.bit_length(), max(abs(x) for x in icoef).bit_length(), ok), flush=True)
            out["crt"] = dict(ok=ok, nprimes=nuse, den_bits=den.bit_length(),
                              coef_bits=max(abs(x) for x in icoef).bit_length())
            if ok:
                Fz = fmpz_poly(icoef)
                content, facs = Fz.factor()
                degs = sorted((f.degree(), m) for f, m in facs)
                print("factorizacion sobre Q: grados", degs, flush=True)
                out["Q_factor_degrees"] = degs
                out["Q_eliminant"] = [str(c) for c in icoef]
                out["Q_factors"] = {}
                for f, m in facs:
                    N = f.degree()
                    cs = [int(x) for x in f.coeffs()]
                    if z0 is not None:
                        A0 = sp.Rational(z0[1])
                        if sum(c * A0 ** i for i, c in enumerate(cs)) == 0:
                            print("  A0 de z0 es raiz del factor Q de grado", N)
                            out["z0_Q_factor"] = N
                    pats, cert, dist = dedekind_block(cs, N, [int(r["p"]) for r in good], extra)
                    print("\nfactor Q grado %d (coef %d bits): primos=%d irreducible en %d, q-ciclo en %d, impar en %d"
                          % (N, max(abs(c) for c in cs).bit_length(), len(pats), len(cert["irreducible"]),
                             len(cert["qcycle"]), len(cert["odd"])), flush=True)
                    for p, d, pt in cert["qcycle"][:3]:
                        print("   q-ciclo q=%d en p=%d patron=%s" % (d, p, pt))
                    for p in cert["irreducible"][:3]:
                        print("   irreducible mod p=%d" % p)
                    for p, pt in cert["odd"][:3]:
                        print("   impar en p=%d patron=%s" % (p, pt))
                    print("   patrones frecuentes:", [(list(k), v) for k, v in dist.most_common(8)], flush=True)
                    out["Q_factors"][str(N)] = dict(
                        coeffs=[str(c) for c in cs], coeff_bits=max(abs(c) for c in cs).bit_length(),
                        n_primes=len(pats), n_irreducible=len(cert["irreducible"]),
                        irreducible_primes=cert["irreducible"][:10],
                        n_qcycle=len(cert["qcycle"]), qcycle=cert["qcycle"][:10],
                        n_odd=len(cert["odd"]), odd_examples=cert["odd"][:10],
                        top_patterns=[(list(k), v) for k, v in dist.most_common(15)],
                        patterns_first200=pats[:200])
    fn = os.path.join(HERE, "data", "case7_dedekind_%s.json" % a.base)
    with open(fn, "w") as fh:
        json.dump(out, fh, default=str)
    print("guardado", fn, "total %.1fs" % (time.time() - t0))


if __name__ == "__main__":
    main()

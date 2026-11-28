"""Validacion: sistema Dedekind (G1..G3) vs. sistema original del tracker (F), N_inv=132 vs 76/77.
Uso: python al6ab5a7b_validate.py A | R1 | B | C   (R1 = eliminante Q en base r1; ver cache)"""
import sys, os, time, pickle, random, math, cmath
from fractions import Fraction
import sympy as sp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import al6ab5a7b_dedekind as dk

SCR = "C:/Users/Gamer/AppData/Local/Temp/claude/5c742ac82b3c70ee/3c42fe9c-2ba8-44a3-ac67-8e2df591e700/scratchpad/"
MG = SCR + "mg_cache.pkl"

_bld = {}
def model():
    if not _bld:
        _bld["m"] = dk.build()
    return _bld["m"]

def F_orig_exact(cv, Xv, etav, a):
    """Residuo ORIGINAL (formulas de al6ab5a7b_inversion.py::eval_system, sin escalas), exacto sympy."""
    c, X, D, b, A = model()
    a4, a3, a2, a1, d0 = a
    lam = etav**3
    sub = {c: cv, X: Xv, D: d0 * etav**4}
    M = sp.Matrix([[sp.sympify(e).subs(sub) for e in A[k]] for k in (7, 6, 5, 4)])
    r = sp.Matrix([-b[7].subs(sub), -b[6].subs(sub), -b[5].subs(sub), a4 * lam**2 - b[4].subs(sub)])
    v = M.LUsolve(r)
    pk = {k: b[k].subs(sub) + sum(A[k][j].subs(sub) * v[j] for j in range(4)) for k in (3, 2, 1)}
    return [sp.nsimplify(sp.simplify(x)) for x in (pk[2] - a2 * lam**3,
            a1 * lam * pk[3] - a3 * pk[1], Xv * pk[1]**2 - a1**2 * lam**7)], sp.simplify(M.det())

def partA():
    t0 = time.time()
    params, z0 = dk.base_from_z0(12)
    print("A: base_from_z0(12) =", tuple(str(x) for x in params), "z0 =", z0)
    print("A: coincide con z0 del enunciado:", [str(x) for x in params] ==
          ['4', '-113070052/3590325', '82645939/79785', '606794/44325', '3'])
    F, det = F_orig_exact(sp.Rational(5, 4), sp.Rational(25, 9), sp.Integer(1), params)
    print("A(i): F_orig(5/4,25/9,1) =", F, " det =", det)
    data, info = dk.prepare(params)
    print("prepare %.1fs" % (time.time() - t0), flush=True)
    from sympy import prevprime
    for p in dk.make_primes(3):
        o = dk.run_prime(p, data)
        prod = 1
        deg = 0
        for x in o["genuine"]:
            co = x["coeffs"]
            val = sum(co[i] * pow(5 * pow(4, -1, p) % p, i, p) for i in range(len(co))) % p
            prod = prod * val % p
            deg += x["deg"] * (x["npts"] if x["deg"] == 1 else 1)
        print("A(ii): p=%d grado genuino total=%d  factores genuinos(deg)=%s  P(5/4) mod p = %d"
              % (p, deg, sorted(x["deg"] for x in o["genuine"]), prod), flush=True)

def stageR1():
    """Eliminante genuino sobre Q en la base entera r1 (CRT de dk.run_prime)."""
    import multiprocessing as mp
    from flint import fmpz_poly, nmod_poly
    params = dk.base_random(1)
    print("R1 base:", tuple(str(x) for x in params), flush=True)
    data, info = dk.prepare(params)
    primes = dk.make_primes(24)
    with mp.Pool(10, initializer=dk._init, initargs=(data,)) as pool:
        res = pool.map(dk._work, primes, chunksize=1)
    res = [r for r in res if "error" not in r]
    good = [r for r in res if dk.summarize(r)[0] == 132 and dk.summarize(r)[1]]
    print("primos buenos:", len(good), "de", len(res), flush=True)
    polys = []
    for r in good:
        pol = nmod_poly([1], r["p"])
        for x in r["genuine"]:
            pol = pol * nmod_poly(x["coeffs"], r["p"])
        polys.append((r["p"], [int(c) for c in pol.coeffs()]))
    nuse = len(polys) - 3
    M = 1; resid = [0] * 133
    for p, co in polys[:nuse]:
        for i in range(133):
            t = ((co[i] - resid[i]) * pow(M, -1, p)) % p
            resid[i] += M * t
        M *= p
    rec = [dk.ratrec(v, M) for v in resid]
    assert all(x is not None for x in rec), "CRT falla"
    den = 1
    for n, d in rec:
        den = den * d // math.gcd(den, d)
    icoef = [n * (den // d) for n, d in rec]
    ok = all([(n * pow(d, -1, p)) % p for n, d in rec] == co for p, co in polys[nuse:])
    print("CRT ok con primos reservados:", ok, flush=True)
    Fz = fmpz_poly(icoef)
    content, facs = Fz.factor()
    print("factorizacion Q (grados):", [(f.degree(), m) for f, m in facs], flush=True)
    pickle.dump(dict(params=[str(x) for x in params], data=data, icoef=icoef), open(SCR + "val_r1.pkl", "wb"))

def ev_poly_mp(dct, c, X, eta):
    return sum(mpmath.mpf(v) * c**m[0] * X**m[1] * eta**m[2] for m, v in dct.items())

def mp_model():
    """b_k, A_k lambdificados a mpmath desde el modelo de al6ab5a7b_monodromy_group (el del tracker)."""
    import al6ab5a7b_monodromy_group as mg
    cc, XX, DD, bE, AE = mg.build_parallel_5a7b_parity_model()
    # identidad simbolica con el build() del script Dedekind
    c2, X2, D2, b2, A2 = dk.build()
    same = all(sp.expand(bE[k] - b2[k]) == 0 and all(sp.expand(AE[k][j] - A2[k][j]) == 0 for j in range(4))
               for k in range(1, 8))
    print("build() Dedekind == build_parallel_5a7b_parity_model() (simbolico, k=1..7):", same, flush=True)
    rows = [7, 6, 5, 4, 3, 2, 1]
    bf = sp.lambdify((cc, XX, DD), [bE[k] for k in rows], modules="mpmath")
    Af = sp.lambdify((cc, XX, DD), [AE[k] for k in rows], modules="mpmath")
    return bf, Af

def F_orig_mp(z, a, bf, Af):
    """Residuo original (eval_system del tracker, sin escalas) en mpmath. Devuelve (F, relF, det)."""
    cv, Xv, ev = z
    a4, a3, a2, a1, d0 = a
    lam = ev**3
    bv = bf(cv, Xv, d0 * ev**4); Av = Af(cv, Xv, d0 * ev**4)
    M = mpmath.matrix([[Av[i][j] for j in range(4)] for i in range(4)])
    r = mpmath.matrix([-bv[0], -bv[1], -bv[2], a4 * lam**2 - bv[3]])
    v = mpmath.lu_solve(M, r)
    det = mpmath.det(M)
    p3 = bv[4] + sum(Av[4][j] * v[j] for j in range(4))
    p2 = bv[5] + sum(Av[5][j] * v[j] for j in range(4))
    p1 = bv[6] + sum(Av[6][j] * v[j] for j in range(4))
    t = [(p2, a2 * lam**3), (a1 * lam * p3, a3 * p1), (Xv * p1**2, a1**2 * lam**7)]
    F = [x - y for x, y in t]
    rel = [abs(x - y) / (abs(x) + abs(y)) for x, y in t]
    return F, rel, det

def stageB():
    from flint import acb_poly, acb, arb, ctx, fmpz_poly
    d = pickle.load(open(SCR + "val_r1.pkl", "rb"))
    data = d["data"]; icoef = d["icoef"]
    nk = lambda dct: {tuple(int(x) for x in m): int(v) for m, v in dct.items()}
    data = dict(g=[nk(x) for x in data["g"]], B={k: [nk(x) for x in l] for k, l in data["B"].items()})
    a = tuple(sp.Integer(x) for x in d["params"]); a_mp = tuple(mpmath.mpf(int(x)) for x in a)
    print("B: base r1 =", d["params"], " grado eliminante genuino =", len(icoef) - 1, flush=True)
    ctx.prec = 700
    mpmath.mp.dps = 80
    roots = acb_poly(icoef).roots(tol=arb('1e-150'), maxprec=3000)
    print("B: raices complejas c:", len(roots), flush=True)
    tomp = lambda x: mpmath.mpf(x.str(70, radius=False))
    cmp_ = [mpmath.mpc(tomp(r.real), tomp(r.imag)) for r in roots]
    # polinomios en eta (c numerico) a partir de B[(i,j)] (c,X,eta) -> eta
    def eta_polys(Bs, cval):
        res = []
        for dct in Bs:
            co = {}
            for m, v in dct.items():
                co[m[2]] = co.get(m[2], 0) + v * cval**m[0]
            n = max(co)
            res.append(acb_poly([co.get(k, 0) for k in range(n + 1)]))
        return res
    def peval(plist, e):
        v = acb(1); nrm = arb(1)
        for pl in plist:
            cs = pl.coeffs()
            v *= pl(e)
            nrm *= sum((abs(x) * abs(e) ** k for k, x in enumerate(cs)), arb(0))
        return abs(v) / nrm
    g = data["g"]
    bf, Af = mp_model()
    out = []
    t0 = time.time()
    for idx, (cr, cm) in enumerate(zip(roots, cmp_)):
        P = [eta_polys(data["B"][k], cr) for k in ((0, 1), (0, 2), (1, 2))]
        cands = []
        for pl in P[0]:
            if pl.degree() < 1: continue
            try:
                cands += list(pl.roots())
            except ValueError:
                cs = [mpmath.mpc(tomp(x.real), tomp(x.imag)) for x in pl.coeffs()]
                rr = mpmath.polyroots(cs[::-1], maxsteps=2000, extraprec=400)
                cands += [acb(str(r.real), str(r.imag)) for r in rr]
                print("   (fallback mpmath polyroots, c#%d, deg %d)" % (idx, pl.degree()), flush=True)
        scored = []
        for e in cands:
            if abs(e) < 1e-30: continue
            val = max(float(peval(P[1], e).mid()), float(peval(P[2], e).mid()))
            scored.append((val, e))
        scored.sort(key=lambda t: t[0])
        best = scored[0]
        f = lambda c_, X_, e_: [ev_poly_mp(gi, c_, X_, e_) for gi in g]
        found = None
        for val, e0 in scored:
            em = mpmath.mpc(tomp(e0.real), tomp(e0.imag))
            cand = {}
            for m, v in g[0].items():
                cand[m[1]] = cand.get(m[1], 0) + mpmath.mpf(v) * cm**m[0] * em**m[2]
            xs = mpmath.polyroots([cand.get(k, 0) for k in range(max(cand), -1, -1)], maxsteps=500, extraprec=200)
            for Xm in xs:
                if abs(Xm) < 1e-30: continue
                try:
                    sol = mpmath.findroot(f, (cm, Xm, em), tol=1e-60, maxsteps=20)
                except Exception:
                    continue
                z = (sol[0], sol[1], sol[2])
                if abs(z[0] - cm) > 1e-40 or abs(z[1]) < 1e-30: continue
                try:
                    F, rel, det = F_orig_mp(z, a_mp, bf, Af)
                except ZeroDivisionError:
                    continue
                if max(rel) < 1e-30 and abs(det) > 1e-20 and abs(z[2]) > 1e-8:
                    found = (z, F, rel, det, val); break
            if found: break
        if found is None:
            print("   !! c#%d sin solucion valida (c=%s)" % (idx, mpmath.nstr(cm, 10)), flush=True)
            z = (cm, mpmath.mpf(0), mpmath.mpf(0)); F, rel, det = [mpmath.inf], [mpmath.inf], mpmath.mpf(0)
        else:
            z, F, rel, det, val = found
        out.append(dict(z=tuple(complex(x) for x in z), zmp=tuple(str(x) for x in z), absF=max(abs(x) for x in F),
                        relF=max(rel), det=abs(det), matchscore=best[0]))
        if idx % 20 == 0:
            print("  c#%d  |c|=%.3g score=%.2e relF=%.2e |det|=%.3e (%.0fs)" % (idx, abs(cm), best[0], float(max(rel)), float(abs(det)), time.time() - t0), flush=True)
    pickle.dump(out, open(SCR + "val_B_r1.pkl", "wb"))
    print("B: soluciones:", len(out), " c distintos:", len(set(round(o["z"][0].real, 8) + 1j * round(o["z"][0].imag, 8) for o in out)))
    print("B: max residuo original absoluto sobre las 132: %.3e" % max(o["absF"] for o in out))
    print("B: max residuo original RELATIVO sobre las 132: %.3e" % max(o["relF"] for o in out))
    print("B: min |det| : %.3e" % min(o["det"] for o in out))
    print("B: max |c|=%.3g min |c|=%.3g ; max|X|=%.3g ; max|eta|=%.3g min|eta|=%.3g" % (
        max(abs(o["z"][0]) for o in out), min(abs(o["z"][0]) for o in out), max(abs(o["z"][1]) for o in out),
        max(abs(o["z"][2]) for o in out), min(abs(o["z"][2]) for o in out)))

import mpmath

_T = {}
def tracker_make():
    """Extrae el texto de run_monodromy_3x3 (tracker + base numerica) hasta 'rng = random.Random' y lo
    ejecuta con la misma semantica; no modifica el archivo original."""
    import io, contextlib
    import al6ab5a7b_monodromy_group as mg
    here = os.path.dirname(os.path.abspath(__file__))
    src = open(os.path.join(here, "al6ab5a7b_monodromy_group.py"), encoding="utf-8").read().split(chr(10))
    i0 = next(i for i, l in enumerate(src) if l.startswith("def run_monodromy_3x3"))
    i1 = next(i for i, l in enumerate(src) if l.startswith("    rng = random.Random"))
    code = chr(10).join(src[i0:i1]) + chr(10) + "    return eval_system, newton_polish, is_valid_root, track_segment, a_base, z0" + chr(10)
    ns = dict(mg.__dict__)
    exec(code, ns)
    with contextlib.redirect_stdout(io.StringIO()):
        return ns["run_monodromy_3x3"]()

def _winit():
    _T["t"] = tracker_make()

def _track(args):
    z0, a_list = args
    ev, npol, isv, trk, a_base, zb = _T["t"]
    z = tuple(z0)
    for k in range(len(a_list) - 1):
        z = trk(z, a_list[k], a_list[k + 1], 0.02, 0.05)
        if z is None:
            return None, k
    return z, len(a_list)

def stageC():
    import multiprocessing as mp
    ev, npol, isv, trk, a_base, zb = tracker_make()
    print("C: base numerica a_base =", a_base, "z_base =", zb, flush=True)
    d = pickle.load(open(SCR + "val_r1.pkl", "rb"))
    a_r1 = tuple(complex(int(x)) for x in d["params"])
    sols = pickle.load(open(SCR + "val_B_r1.pkl", "rb"))
    sols = [s_ for s_ in sols if s_["det"] > 0]
    rng = random.Random(4242)
    rt = lambda: tuple(a_base[k] * (0.45 + 1.1 * rng.random()) * cmath.exp(2j * math.pi * rng.random()) for k in range(5))
    path = [a_r1, rt(), a_base]
    print("C: caminos r1 -> via -> base numerico; soluciones de partida:", len(sols), flush=True)
    t0 = time.time()
    with mp.Pool(10, initializer=_winit) as pool:
        res = pool.map(_track, [(s_["z"], path) for s_ in sols], chunksize=1)
    ok = [(i, r[0]) for i, r in enumerate(res) if r[0] is not None]
    print("C: trayectorias exitosas %d/%d (%.0fs); fallos en segmento: %s" % (len(ok), len(sols), time.time() - t0,
          [(i, r[1]) for i, r in enumerate(res) if r[0] is None][:20]), flush=True)
    ends = [z for _, z in ok]
    dv = lambda u, v: max(abs(u[i] - v[i]) / max(1.0, abs(u[i]), abs(v[i])) for i in range(3))
    distinct = []
    for z in ends:
        if all(dv(z, w) > 1e-6 for w in distinct):
            distinct.append(z)
    print("C: finales distintos:", len(distinct), flush=True)
    pickle.dump(dict(ends=ends, distinct=distinct, a_base=a_base), open(SCR + "val_C_ends.pkl", "wb"))
    roots, _ = pickle.load(open(MG, "rb"))
    print("C: hojas del tracker numerico (mg_cache.pkl):", len(roots))
    matched = 0; mi = set()
    for r in roots:
        best = min(range(len(distinct)), key=lambda j: dv(r, distinct[j]))
        if dv(r, distinct[best]) < 1e-6:
            matched += 1; mi.add(best)
    print("C: hojas del tracker emparejadas con las %d soluciones: %d / %d (emparejamientos unicos %d)" % (len(distinct), matched, len(roots), len(mi)))
    un = [distinct[j] for j in range(len(distinct)) if j not in mi]
    print("C: no alcanzadas:", len(un))
    def desc(z):
        c_, X_, e_ = z
        return dict(c=abs(c_), X=abs(X_), eta=abs(e_), XoverC2=abs(X_ / (16 * c_ ** 2)) if c_ != 0 else float("inf"))
    import statistics
    for nm, grp in (("alcanzadas", [distinct[j] for j in sorted(mi)]), ("NO alcanzadas", un)):
        if not grp: continue
        ds = [desc(z) for z in grp]
        for key in ("c", "X", "eta", "XoverC2"):
            v = sorted(x[key] for x in ds)
            print("   %-13s |%s|: min %.3g  mediana %.3g  max %.3g" % (nm, key, v[0], v[len(v) // 2], v[-1]))
        print("   %-13s max(|c|,|X|,|eta|): min %.3g mediana %.3g max %.3g" % (nm, *(lambda v: (v[0], v[len(v)//2], v[-1]))(sorted(max(x["c"], x["X"], x["eta"]) for x in ds))))
        print("   %-13s min(|c|,|eta|): min %.3g mediana %.3g max %.3g" % (nm, *(lambda v: (v[0], v[len(v)//2], v[-1]))(sorted(min(x["c"], x["eta"]) for x in ds))))
        print("   %-13s #(|X|>1e6 o |c|>1e6 o |eta|>1e6): %d ; #(min(|c|,|eta|)<1e-5): %d ; #|X/16c^2-1|<1e-3: %d" % (nm,
              sum(1 for x in ds if max(x["c"], x["X"], x["eta"]) > 1e6), sum(1 for x in ds if min(x["c"], x["eta"]) < 1e-5),
              sum(1 for x in ds if abs(x["XoverC2"] - 1) < 1e-3)))
    pickle.dump(un, open(SCR + "val_C_unreached.pkl", "wb"))

if __name__ == "__main__":
    {"A": partA, "R1": stageR1, "B": stageB, "C": stageC}[sys.argv[1]]()

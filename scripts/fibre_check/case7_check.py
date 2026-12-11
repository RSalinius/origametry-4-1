"""
fibre_check / caso 7 (AL6ab7aa), base r1 = (-2,2,8,7,-2): clasificacion factor a factor
del eliminante COMPLETO en A (nada se descarta antes de decidir), mod p ~ 2^62.

Pipeline (reutiliza prepare() de case7_dedekind.py; todo lo demas es nuevo):
  G1..G4 (Z, irreducibles) --Res_X--> R_1j (se registran TODOS los factores; B, A+4 son
  denominadores de F_i) --> S_1j --Res_slot2--> T_ab(A,slot3) (se registran TODOS los
  factores, incluidos los puros en A o en slot3) --> candidatos A: factores irreducibles de
  Res_slot3(f_i,f_j) para todas las ternas + factores puros en A + (si hay T identicamente 0
  en alguna fibra) resolucion directa.  Para cada candidato se resuelve exactamente la fibra
  (slot3, slot2, X) sobre F_p[A]/f y se anota el motivo de cada fallo.
`--swap 1` intercambia los papeles de B y lam (segundo pipeline casi independiente).
"""
import sys, os, time, json
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, ".."))
import case7_dedekind as C
from flint import (nmod_mpoly_ctx, nmod_poly, fq_default_ctx, fq_default_poly_ctx,
                   fmpz_mod_poly_ctx)

VN = C.VN


def swap_dict(d):
    return {(m[0], m[1], m[3], m[2]): v for m, v in d.items()}


def monic_key(f, p):
    cs = [int(x) for x in f.coeffs()]
    inv = pow(cs[-1], -1, p)
    return tuple((c * inv) % p for c in cs)


def solve_fiber(Kf, PK, p, Aval, data_p, sw, reasons, tag):
    """Fibra exacta sobre A (elemento de Kf).  Devuelve (npts_en_Fp(A)-conjugados, flags).
    slots: 2 = primera eliminada, 3 = segunda.  sw=False: slot2=B, slot3=lam."""
    iB, iL = (3, 2) if sw else (2, 3)
    a0 = Kf(data_p["a0"])
    Ael = Kf.gen() if Aval is None else Aval
    vals = {} if Aval is None else {1: Aval}
    # lam-slot (slot 3) gcd of the three T's (todos los factores, nada quitado)
    h = None
    allzero = True
    for T in data_p["Tfull"]:
        pol = PK(C.group_eval(T, Kf, 3, vals))
        if pol.degree() >= 0:
            allzero = False
            h = pol if h is None else h.gcd(pol)
    if allzero or h is None:
        reasons["T identicamente 0 en esta fibra (NO RESUELTO)"] += 1
        return 0, ["T-zero"]
    if h.degree() <= 0:
        reasons["sin raiz comun en slot3 (resultante anulada por coef. lider)"] += 1
        return 0, []
    npts = 0
    flags = []
    for fac, mlt in h.factor()[1]:
        if fac.degree() != 1:
            if Aval is None:
                reasons["slot3 en extension sobre F_p[A]/f (NO RESUELTO)"] += 1
                flags.append("slot3-ext-unresolved")
                continue
            fz = fmpz_mod_poly_ctx(p)
            cs = [int(str(c)) for c in fac.coeffs()]
            K2 = fq_default_ctx(modulus=fz(cs))
            PK2 = fq_default_poly_ctx(K2)
            A2 = K2(int(str(Aval)))
            n2, f2 = points_given_slot3(K2, PK2, {1: A2}, A2, K2.gen(), mlt, data_p, sw, reasons, iB, iL)
            npts += n2 * fac.degree()
            flags += ["slot3-ext%d:" % fac.degree() + x for x in f2]
            continue
        lv = -fac.coeffs()[0] / fac.coeffs()[1]
        n1, f1 = points_given_slot3(Kf, PK, vals, Ael, lv, mlt, data_p, sw, reasons, iB, iL)
        npts += n1
        flags += f1
    return npts, flags


def points_given_slot3(Kf, PK, vals, Ael, v3, mlt, data_p, sw, reasons, iB, iL):
    a0 = Kf(data_p["a0"])
    flags = []
    npts = 0
    v2 = dict(vals); v2[1] = Ael; v2[3] = v3
    hb = None
    for Sd in data_p["S"]:
        pol = PK(C.group_eval(Sd, Kf, 2, v2))
        hb = pol if hb is None else hb.gcd(pol)
    if hb.degree() <= 0:
        reasons["sin raiz comun en slot2 (S_1j incompatibles)"] += 1
        return 0, flags
    for fb, mb in hb.factor()[1]:
        if fb.degree() != 1:
            flags.append("slot2-ext-unresolved")
            reasons["slot2 en extension (NO RESUELTO)"] += 1
            continue
        bv = -fb.coeffs()[0] / fb.coeffs()[1]
        v4 = dict(v2); v4[2] = bv
        hx = None
        for gd in data_p["g"]:
            pol = PK(C.group_eval(gd, Kf, 0, v4))
            hx = pol if hx is None else hx.gcd(pol)
        if hx.degree() <= 0:
            reasons["sin X comun (G_i incompatibles en X)"] += 1
            continue
        for fx, mx in hx.factor()[1]:
            if fx.degree() != 1:
                flags.append("X-ext-unresolved"); reasons["X en extension (NO RESUELTO)"] += 1
                continue
            xv = -fx.coeffs()[0] / fx.coeffs()[1]
            bval, lval = (v4[3], v4[2]) if sw else (v4[2], v4[3])  # (B, lam)
            bad = []
            if Ael == 0: bad.append("A=0")
            if Ael + 4 == 0: bad.append("A=-4")
            if bval == 0: bad.append("B=0")
            if lval == 0: bad.append("lam=0")
            if xv == 0: bad.append("X=0")
            if 4 * bval ** 3 + a0 * Ael ** 3 * lval ** 4 == 0: bad.append("1-A*mu=0")
            pt = (xv, Ael, v4[2], v4[3])
            for gd in data_p["g"]:
                s = Kf(0)
                for m, c in gd.items():
                    s += Kf(c) * xv ** m[0] * Ael ** m[1] * v4[2] ** m[2] * v4[3] ** m[3]
                if s != 0:
                    bad.append("G!=0")
            if bad:
                reasons["punto con " + "+".join(bad)] += 1
            else:
                npts += 1
                reasons["GENUINO"] += 1
                if C.jac_det(Kf, data_p["gJ"], pt) == 0:
                    flags.append("singular(Jacobiano=0)")
                if mlt > 1 or mb > 1 or mx > 1:
                    flags.append("mult(%d,%d,%d)" % (mlt, mb, mx))
    return npts, flags


def run(p, data, sw):
    t0 = time.time()
    g_raw = [swap_dict(d) if sw else d for d in data["g"]]
    S_raw = {k: (swap_dict(d) if sw else d) for k, d in data["S"].items()}
    c4 = nmod_mpoly_ctx.get(VN, p, "lex")
    c2 = nmod_mpoly_ctx.get(("A", "lam"), p, "lex")
    S = {k: c4.from_dict({m: v % p for m, v in d.items()}) for k, d in S_raw.items()}
    pairs = (("12", "13"), ("12", "14"), ("13", "14"))
    rec = {"p": p, "swap": sw, "T_factors": [], "notes": []}
    Tf, Tfull, Apure, keyset = [], [], {}, []
    for a, b in pairs:
        T = S[a].resultant(S[b], "B")
        T2 = c2.from_dict({(m[1], m[3]): v for m, v in T.to_dict().items()})
        facs = T2.factor()[1]
        full = c2.from_dict({(0, 0): 1})
        big = []
        lst = []
        for f, m in facs:
            dA, dl = f.degrees()
            lst.append((dA, dl, m))
            full *= f ** m
            if dA == 0:
                dd = f.to_dict()
                lst[-1] = (dA, dl, m, "puro slot3: " + ("monomio" if len(dd) == 1 else "NO monomio"))
                if len(dd) != 1:
                    rec["notes"].append("factor puro en slot3 NO monomial en T%s%s" % (a, b))
            elif dl == 0:
                Apure[monic_key(f.to_dict() and nmod_poly([int(f.to_dict().get((i, 0), 0)) for i in range(dA + 1)], p), p)] = (a, b)
                lst[-1] = (dA, dl, m, "puro en A")
            else:
                big.append(f)
        rec["T_factors"].append(dict(pair=(a, b), factors=lst))
        Tf.append(big)
        Tfull.append({(m[0], m[1]): int(v) for m, v in full.to_dict().items()})
        keyset.append([tuple(sorted(f.to_dict().items())) for f in big])
    # coincidencias de factores entre T's (resultante identicamente 0)
    coinc = []
    for i, ki in enumerate(keyset):
        for j in range(i + 1, 3):
            for x, a1 in enumerate(ki):
                for y, a2 in enumerate(keyset[j]):
                    if a1 == a2:
                        coinc.append((i, x, j, y))
    rec["shared_factors_between_T"] = coinc

    def uni(U):
        d = U.to_dict()
        if not d:
            return nmod_poly([0], p)
        n = max(m[0] for m in d)
        return nmod_poly([int(d.get((i, 0), 0)) for i in range(n + 1)], p)
    triples = [(i, j, k) for i in range(len(Tf[0])) for j in range(len(Tf[1])) for k in range(len(Tf[2]))]
    Uab, Uac = {}, {}
    for (i, j, k) in triples:
        if (i, j) not in Uab:
            Uab[(i, j)] = uni(Tf[0][i].resultant(Tf[1][j], "lam"))
        if (i, k) not in Uac:
            Uac[(i, k)] = uni(Tf[0][i].resultant(Tf[2][k], "lam"))
    rec["n_triples"] = len(triples)
    rec["T_big_degrees"] = [[list(f.degrees()) for f in L] for L in Tf]
    cand = {}
    tri_deg = {}
    for (i, j, k) in triples:
        a_, b_ = Uab[(i, j)], Uac[(i, k)]
        if a_.degree() < 0 and b_.degree() < 0:
            rec["notes"].append("terna %s con ambas resultantes identicamente 0" % str((i, j, k)))
            continue
        gg = a_.gcd(b_)
        if gg.degree() <= 0:
            tri_deg[str((i, j, k))] = 0
            continue
        dd = gg.gcd(gg.derivative())
        sq = gg / dd if dd.degree() > 0 else gg
        tri_deg[str((i, j, k))] = (sq.degree(), gg.degree())
        for f, m in sq.factor()[1]:
            cand.setdefault(monic_key(f, p), []).append(((i, j, k), m))
    rec["triple_sqfree_deg"] = tri_deg
    for k in Apure:
        cand.setdefault(k, []).append(("A-pure", 1))
    rec["n_candidates"] = len(cand)
    rec["t_elim"] = time.time() - t0
    data_p = dict(Tfull=[C.ab_to_4(d) for d in Tfull],
                  S=[{m: v % p for m, v in d.items()} for d in S_raw.values()],
                  g=[{m: v % p for m, v in d.items()} for d in g_raw],
                  a0=(data["a0"][0] * pow(data["a0"][1], -1, p)) % p, p=p)
    data_p["gJ"] = dict(g=data_p["g"])
    fz = fmpz_mod_poly_ctx(p)
    per = []
    gen_polys = []
    allreasons = Counter()
    for key, trs in sorted(cand.items(), key=lambda kv: len(kv[0])):
        dg = len(key) - 1
        reasons = Counter()
        if dg == 1:
            Kf = fq_default_ctx(p, 1)
            Aval = Kf((-key[0]) % p)
        else:
            Kf = fq_default_ctx(modulus=fz(list(key)))
            Aval = None
        PK = fq_default_poly_ctx(Kf)
        npts, flags = solve_fiber(Kf, PK, p, Aval, data_p, sw, reasons, "")
        per.append(dict(deg=dg, npts=npts, flags=flags, reasons=dict(reasons),
                        origin=[str(t) for t in trs][:3], A_root=(int(Aval) if Aval is not None else None) if dg == 1 else None))
        if npts > 0:
            gen_polys.append(key)
        for r_, n_ in reasons.items():
            allreasons[(r_ if npts == 0 else "[factor genuino] " + r_)] += n_
    rec["candidates"] = per
    rec["genuine_degrees"] = sorted(c["deg"] * 1 for c in per if c["npts"] > 0)
    rec["genuine_total"] = sum(c["deg"] * c["npts"] for c in per if c["npts"] > 0)
    rec["genuine_npts_not_1"] = [c["deg"] for c in per if c["npts"] > 1]
    rec["genuine_flags"] = [c["flags"] for c in per if c["npts"] > 0 and c["flags"]]
    sp_ = [c for c in per if c["npts"] == 0]
    rec["spurious_by_reason"] = {}
    for c in sp_:
        k = "; ".join(sorted(c["reasons"])) or "(sin fibra)"
        rec["spurious_by_reason"].setdefault(k, []).append(c["deg"])
    prod = nmod_poly([1], p)
    for key in gen_polys:
        prod = prod * nmod_poly(list(key), p)
    rec["genuine_poly_degree"] = prod.degree()
    rec["genuine_poly_squarefree"] = bool(prod.gcd(prod.derivative()).degree() == 0)
    rec["genuine_poly_coeffs"] = [int(c) for c in prod.coeffs()]
    rec["time"] = time.time() - t0
    return rec


if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--pidx", type=int, default=0)
    ap.add_argument("--swap", type=int, default=0)
    a = ap.parse_args()
    p = C.make_primes(a.pidx + 1)[a.pidx]
    gen = C.build_generic()
    params = C.base_random(1)
    assert [int(x) for x in params] == [-2, 2, 8, 7, -2], params
    data, info = C.prepare(gen, params)
    rec = run(p, data, bool(a.swap))
    rec["info"] = info
    fn = os.path.join(HERE, "..", "data", "fibre_check_case7_p%d_sw%d.json" % (a.pidx, a.swap))
    json.dump(rec, open(fn, "w"), default=str)
    print(json.dumps({k: v for k, v in rec.items() if k not in ("candidates", "genuine_poly_coeffs")}, default=str, indent=1))

"""AL6ab5a7b r1: soluciones del sistema ORIGINAL (7 incognitas c,X,eta,beta,gamma,p,q; 4 lineales + 3 no lineales)
con det(M)=0 en la componente L=0 (X=0, c=0, 2c-1=0 se excluyen por hipotesis de la carta).
Condicion necesaria de consistencia: todos los menores 5x5 de la matriz aumentada [N|rho] (6x5) se anulan,
N = filas de M, E2, E3.  En L=0 (X=X_L(c,eta)) y phi(c,eta)=0 (adj(M) r = 0) se toman los menores con
3 filas de M + E2 + E3 y se calcula gcd_c Res_eta(phi, Delta_S~) mod p."""
import sys, os, json, itertools, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, ".."))
sys.path.insert(0, HERE)
import sympy as sp
import al6ab5a7b_dedekind as B
import case5_check as K5
from flint import nmod_mpoly_ctx, nmod_poly, fmpz_mpoly_ctx

a4, a3, a2, a1, d0 = K5.PARAMS
cc, XX, D, b, A = B.build()
c, X, eta = sp.symbols("c X eta")
sub = {D: d0 * eta ** 4}
lam = eta ** 3
def tosym(e): return sp.expand(sp.sympify(e).subs(sub).subs({cc: c, XX: X}))
rowsM = [[tosym(e) for e in A[k]] for k in (7, 6, 5, 4)]
rhsM = [tosym(-b[7]), tosym(-b[6]), tosym(-b[5]), tosym(a4 * lam ** 2 - b[4])]
rowE2 = [tosym(e) for e in A[2]]; rhsE2 = tosym(a2 * lam ** 3 - b[2])
rowE3 = [tosym(a1 * lam * A[3][j] - a3 * A[1][j]) for j in range(4)]; rhsE3 = tosym(a3 * b[1] - a1 * lam * b[3])
rows = [r + [h] for r, h in zip(rowsM, rhsM)] + [rowE2 + [rhsE2], rowE3 + [rhsE3]]  # 6 filas x 5 cols
print("filas listas", flush=True)
t0 = time.time()
res = {}
for p in K5.B.make_primes(2):
    ctx = nmod_mpoly_ctx.get(("c", "X", "eta"), p, "lex")
    def conv(e):
        pl = sp.Poly(e, c, X, eta)
        return ctx.from_dict({m: int(v) % p for m, v in pl.terms()}) if pl.terms() else ctx.from_dict({})
    R = [[conv(e) for e in r] for r in rows]
    def det(M):
        n = len(M)
        if n == 1: return M[0][0]
        s = ctx.from_dict({})
        for j in range(n):
            minor = [row[:j] + row[j + 1:] for row in M[1:]]
            t = M[0][j] * det(minor)
            s = s + t if j % 2 == 0 else s - t
        return s
    cg, Xg, eg = ctx.gens()
    # X_L = Nn/(2c+1)
    Nn = 2 * (-16 * cg ** 3 + 8 * cg ** 2 - 6 * cg * eg ** 4 * (1) + 4 * cg + 3 * eg ** 4 - 2)
    den = 2 * cg + 1
    # phi
    ctxz = fmpz_mpoly_ctx.get(("c", "X", "eta"), "lex")
    data, zrec = K5.zlevel()
    g = [ctxz.from_dict(d) for d in data["g"]]
    phi = [f for f, m in g[0].resultant(g[1], "X").factor()[1] if list(f.degrees()) == [3, 0, 8]][0]
    ph = ctx.from_dict({m: int(v) % p for m, v in phi.to_dict().items()})
    gl = []
    # sanity: L(X_L)=0
    L = lambda Xv: 2 * Xv * cg + Xv + 32 * cg ** 3 - 16 * cg ** 2 + 12 * cg * eg ** 4 * d0 // 2 * 1
    out = []; tots_list = []
    for S in itertools.combinations(range(4), 3):
        rs = [R[i] for i in S] + [R[4], R[5]]
        Dl = det(rs)
        d = Dl.to_dict()
        if not d:
            out.append(("menor identicamente 0", S)); continue
        dX = max(m[1] for m in d)
        byk = {}
        for m, v in d.items():
            byk.setdefault(m[1], {})[(m[0], 0, m[2])] = v
        tot = ctx.from_dict({})
        for k, dd in byk.items():
            tot = tot + ctx.from_dict(dd) * Nn ** k * den ** (dX - k)
        E = ph.resultant(tot, "eta") if tot.to_dict() else ctx.from_dict({})
        ed = E.to_dict()
        n = max(m[0] for m in ed) if ed else 0
        u = nmod_poly([int(ed.get((i, 0, 0), 0)) for i in range(n + 1)], p)
        tots_list.append(tot)
        out.append((S, dX, u))
        print("p=%d menor %s degX=%d  deg Res_eta(phi,Delta~)=%d (%.0fs)" % (p, S, dX, u.degree(), time.time() - t0), flush=True)
    G = None
    for o in out:
        if isinstance(o[0], str): continue
        G = o[2] if G is None else G.gcd(o[2])
    # tambien c = -1/2 (den=0) y la propia fila: comprobar aparte
    print("p=%d gcd_c de Res_eta(phi,Delta~_S) sobre los 4 menores: grado %s" % (p, G.degree() if G is not None else None), flush=True)
    res[p] = dict(gcd_deg=(G.degree() if G is not None else None), gcd=([int(x) for x in G.coeffs()] if G is not None and G.degree() < 8 else "grande"))
    if G is not None and G.degree() > 0:
        print("   factores del gcd:", [(f.degree(), m) for f, m in G.factor()[1]])
    # ---- etapa 2: resolver cada factor del gcd ----
    from flint import fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx
    fz = fmpz_mod_poly_ctx(p)
    A1sym = [tosym(e) for e in A[1]]; b1sym = tosym(b[1])
    def dictmod(e):
        pl = sp.Poly(e, c, X, eta)
        return {m: (int(sp.Rational(v).p) * pow(int(sp.Rational(v).q), -1, p)) % p for m, v in pl.terms()}
    Rd = [[dictmod(e) for e in r] for r in rows]; A1d = [dictmod(e) for e in A1sym]; b1d = dictmod(b1sym)
    def evd(dct, K, cv, Xv, ev):
        s_ = K(0)
        for m, v in dct.items():
            s_ += K(v) * cv ** m[0] * Xv ** m[1] * ev ** m[2]
        return s_
    outcomes = []
    for f, mult in G.factor()[1]:
        dg = f.degree(); fm = f * pow(int(f.leading_coefficient()), -1, p)
        if dg == 1:
            K = fq_default_ctx(p, 1); cv = K((-int(fm[0])) % p)
        else:
            K = fq_default_ctx(modulus=fz([int(x) for x in fm.coeffs()])); cv = K.gen()
        PK = fq_default_poly_ctx(K)
        def evc(F, K=K, PK=PK, cv=cv):
            cs = {}
            for mm, v in F.to_dict().items(): cs.setdefault(mm[2], []).append((mm[0], int(v)))
            co = [K(0)] * (max(cs) + 1)
            for j, l in cs.items():
                s_ = K(0)
                for i, v in l: s_ += K(v) * cv ** i
                co[j] = s_
            return PK(co)
        h = evc(ph)
        for tt in tots_list:
            h = h.gcd(evc(tt))
        info = dict(deg_c=dg, mult=mult)
        if h.degree() <= 0:
            info["result"] = "sin eta comun con phi"; outcomes.append(info); continue
        notes = []
        for fac, mu in h.factor()[1]:
            Kc, cvc = K, cv
            if fac.degree() != 1:
                if dg != 1:
                    notes.append("eta en extension (NO RESUELTO, grado %d)" % fac.degree()); continue
                Kc = fq_default_ctx(modulus=fz([int(str(x)) for x in fac.coeffs()])); cvc = Kc(int(str(cv))); ev = Kc.gen()
            else:
                ev = -fac.coeffs()[0] / fac.coeffs()[1]
            denv = 2 * cvc + 1
            if denv == 0: notes.append("2c+1=0"); continue
            Nv = 2 * (-16 * cvc ** 3 + 8 * cvc ** 2 - 6 * cvc * ev ** 4 + 4 * cvc + 3 * ev ** 4 - 2)
            Xv = Nv / denv
            reason = []
            if cvc == 0: reason.append("c=0")
            if 2 * cvc - 1 == 0: reason.append("2c-1=0")
            if Xv == 0: reason.append("X=0")
            if ev == 0: reason.append("eta=0")
            # sistema lineal 6x4 | rhs
            Mx = [[evd(Rd[i][j], Kc, cvc, Xv, ev) for j in range(5)] for i in range(6)]
            # eliminacion gaussiana
            def rank_aug(Mx, ncols):
                Mx = [r[:] for r in Mx]; rk = 0; piv = []
                for col in range(ncols):
                    pr = next((r for r in range(rk, len(Mx)) if Mx[r][col] != 0), None)
                    if pr is None: continue
                    Mx[rk], Mx[pr] = Mx[pr], Mx[rk]
                    inv = Mx[rk][col].inverse()
                    Mx[rk] = [x * inv for x in Mx[rk]]
                    for r in range(len(Mx)):
                        if r != rk and Mx[r][col] != 0:
                            fct = Mx[r][col]; Mx[r] = [x - fct * y for x, y in zip(Mx[r], Mx[rk])]
                    piv.append(col); rk += 1
                return rk, Mx, piv
            rkN, red, piv = rank_aug(Mx, 4)
            inconsistent = any(all(x == 0 for x in red[r][:4]) and red[r][4] != 0 for r in range(rkN, 6))
            if inconsistent:
                notes.append("sistema lineal 6x4 inconsistente (rango N=%d)" % rkN + (" [" + "+".join(reason) + "]" if reason else "")); continue
            if rkN < 4:
                notes.append("CONSISTENTE con rango %d<4 (familia de v) [" % rkN + "+".join(reason) + "]"); continue
            v = [red[i][4] for i in range(4)]
            p1 = evd(b1d, Kc, cvc, Xv, ev) + sum((evd(A1d[j], Kc, cvc, Xv, ev) * v[j] for j in range(4)), Kc(0))
            quad = Xv * p1 ** 2 - a1 ** 2 * ev ** 21
            if quad == 0:
                notes.append("SOLUCION ORIGINAL con det=0 !! [" + "+".join(reason) + "]")
            else:
                notes.append("consistente pero X p1^2 != a1^2 lam^7 (cuadratica falla)" + (" [" + "+".join(reason) + "]" if reason else ""))
        info["result"] = notes; outcomes.append(info)
        print("   c-factor deg %d mult %d ->" % (dg, mult), notes, flush=True)
    res[p]["outcomes"] = outcomes
json.dump(res, open(os.path.join(HERE, "..", "data", "fibre_check_case5_det0.json"), "w"), default=str)

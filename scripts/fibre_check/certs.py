"""Reconstruccion CRT (caso 5), irreducibilidad sobre Q y certificados de Dedekind con primos explicitos."""
import sys, os, json, math, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, ".."))
from flint import fmpz_poly, nmod_poly
from sympy import isprime, primerange
import al6ab5a7b_dedekind as B

def parity(pat): return sum(d - 1 for d in pat) % 2

def scan(cs, N, lo=10**6, count=4000, want=3):
    lc = cs[-1]
    qc, odd, irr, n_ok = [], [], [], 0
    for q in primerange(lo, lo + 40 * count):
        if len(qc) >= want and len(odd) >= want and len(irr) >= want and n_ok > count: break
        if lc % q == 0: continue
        fp = nmod_poly([c % q for c in cs], q)
        if fp.gcd(fp.derivative()).degree() > 0: continue
        n_ok += 1
        pat = sorted(g.degree() for g, m in fp.factor()[1])
        if len(pat) == 1: irr.append(q)
        if parity(pat) == 1 and len(odd) < want: odd.append((q, pat))
        for d in pat:
            if isprime(d) and N / 2 < d <= N - 3:
                if len(qc) < want: qc.append((q, d, pat))
                break
        if n_ok >= count: break
    return dict(n_primes_used=n_ok, irreducible_mod_q=irr[:want], qcycle=qc, odd=odd)

def report(name, icoef, N, extra_primes=()):
    t = time.time()
    f = fmpz_poly(icoef)
    content, facs = f.factor()
    print(name, "factorizacion sobre Q:", [(g.degree(), m) for g, m in facs], "contenido", content, "(%.1fs)" % (time.time() - t), flush=True)
    cs = [int(c) for c in f.coeffs()]
    print("   grado", f.degree(), "lc bits", abs(cs[-1]).bit_length(), "max coef bits", max(abs(c) for c in cs).bit_length())
    r = scan(cs, N)
    print("   certificados:", json.dumps(r), flush=True)
    return r

if __name__ == "__main__":
    # ---- caso 7 ----
    d7 = json.load(open(os.path.join(HERE, "..", "data", "case7_dedekind_r1.json")))
    icoef7 = [int(x) for x in d7["Q_eliminant"]]
    # comparacion con mis polinomios mod p
    for pi in (0, 1):
        r = json.load(open(os.path.join(HERE, "..", "data", "fibre_check_case7_p%d_sw0.json" % pi)))
        p = r["p"]
        mine = [int(x) for x in r["genuine_poly_coeffs"]]
        q = nmod_poly([c % p for c in icoef7], p)
        lc = pow(int(q.coeffs()[-1]), -1, p)
        theirs = [int(c) * lc % p for c in q.coeffs()]
        print("caso7 p=%d: mi polinomio genuino == reduccion de Q_eliminant:" % p, mine == theirs)
    rep7 = report("caso7", icoef7, 215)
    # ---- caso 5 ----
    d5 = json.load(open(os.path.join(HERE, "..", "data", "fibre_check_case5_n36.json")))
    good = [r for r in d5["res"] if "error" not in r and r["genuine_total"] == 132 and r["genuine_ok"] and r["genuine_poly_squarefree"]]
    print("caso5: primos buenos", len(good), "de", len(d5["res"]))
    nuse = len(good) - 3
    M = 1; resid = [0] * 133
    for r in good[:nuse]:
        p = r["p"]; co = r["genuine_poly"]; assert len(co) == 133 and co[-1] == 1
        for i in range(133):
            t = ((co[i] - resid[i]) * pow(M, -1, p)) % p
            resid[i] += M * t
        M *= p
    rec = [B.ratrec(v, M) for v in resid]
    assert all(x is not None for x in rec), "ratrec fallo"
    den = 1
    for n, dd in rec: den = den * dd // math.gcd(den, dd)
    icoef5 = [n * (den // dd) for n, dd in rec]
    ok = all([(n * pow(dd, -1, r["p"])) % r["p"] for n, dd in rec] == r["genuine_poly"] for r in good[nuse:])
    print("caso5: reconstruido con %d primos (%d bits), den bits %d, verificado en %d primos reservados: %s" % (nuse, M.bit_length(), den.bit_length(), len(good) - nuse, ok))
    json.dump(dict(coeffs=[str(c) for c in icoef5]), open(os.path.join(HERE, "..", "data", "fibre_check_case5_Qpoly.json"), "w"))
    rep5 = report("caso5", icoef5, 132)
    json.dump(dict(case7=rep7, case5=rep5), open(os.path.join(HERE, "..", "data", "fibre_check_certs.json"), "w"), default=str)

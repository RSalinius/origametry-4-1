"""Lema de phi (AL6ab5a7b r1): puntos genuinos (det != 0) sobre phi(c,eta)=0.
Si q=(c0,eta0) con phi(q)=0 y existe raiz X' comun a g1,g2,g3 distinta de la rama X_Gamma,
entonces Psi_ij(q)=0 para las tres (Psi_ij = R_ij sin phi ni (2c-1)).  Se calcula
V(phi, Psi_01, Psi_02, Psi_12) en el plano (c,eta) mod p (Res_eta + gcd)."""
import sys, os, json
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import case5_check as K5
from flint import nmod_mpoly_ctx, nmod_poly, fmpz_mpoly_ctx
data, zrec = K5.zlevel()
ctxz = fmpz_mpoly_ctx.get(("c", "X", "eta"), "lex")
g = [ctxz.from_dict(d) for d in data["g"]]
R01 = g[0].resultant(g[1], "X")
phi = [f for f, m in R01.factor()[1] if list(f.degrees()) == [3, 0, 8]][0]
phid = {m: int(v) for m, v in phi.to_dict().items()}
res = {}
for p in K5.B.make_primes(2):
    ctx = nmod_mpoly_ctx.get(("c", "X", "eta"), p, "lex")
    to = lambda d: ctx.from_dict({m: v % p for m, v in d.items()})
    ph = to(phid)
    Es = []
    for k, l in data["B"].items():
        Bk = ctx.from_dict({(0, 0, 0): 1})
        for d in l: Bk *= to(d)
        E = ph.resultant(Bk, "eta")
        d = E.to_dict()
        n = max(m[0] for m in d) if d else 0
        Es.append(nmod_poly([int(d.get((i, 0, 0), 0)) for i in range(n + 1)], p))
    G = Es[0].gcd(Es[1]).gcd(Es[2])
    print("p=%d degs Res_eta(phi,Psi_ij)=%s  gcd degree=%d" % (p, [e.degree() for e in Es], G.degree()), flush=True)
    res[p] = dict(degs=[e.degree() for e in Es], gcd_deg=G.degree())
    # phi irreducible mod p?
    print("   phi factor mod p degrees:", [list(f.degrees()) for f, m in ph.factor()[1]])
json.dump(res, open(os.path.join(HERE, "..", "data", "fibre_check_case5_phi.json"), "w"))

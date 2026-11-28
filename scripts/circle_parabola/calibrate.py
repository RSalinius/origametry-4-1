"""Calibracion del modelo circulo-parabola AL3a6b* contra los grados de Alperin-Lang.
Para cada axioma: grado del eliminante en m (afin), y numero de soluciones
(grados de factores irreducibles tras una forma lineal generica w = m' + t u con
m = Moebius(m') para incluir m=infinito).  Uso: python calibrate.py [nombres...] [--seed N]"""
import sys, random, json, time
sys.path.insert(0, "scripts/circle_parabola")
from cp_model import *
import sympy as sp, flint

AL = {"4b":3,"5aa":4,"5ab":6,"5a7a":6,"5a7b":8,"5bb":3,"5b7a":8,"5b7b":7,"8":4,"9":6,
      "7aa":10,"7ab":10,"7bb":8,"5a10a":8,"7a10b":10}

def eqeq(p, q, which=(0,1)):   # igualdad proyectiva de dos 3-vectores: 2 componentes del producto cruz
    c = cross(p, q); return [sp.expand(c[i]) for i in which]

def system(name, rng, var=None):
    """devuelve lista de ecuaciones polinomicas en m,u (generico)"""
    r = lambda: rnd(rng)
    P = (r(), r()); pt = lambda: (r(), r()); ln = lambda: (r(), r(), r())
    if name == "4b":     # Fb(L) = Fa y Fa por P:  P en Fb(L)  (m queda determinado)
        return [inc((P[0],P[1],1), refb_ln(ln()))], "u"
    if name == "5aa": return [AL5a(P,pt()), AL5a(P,pt())], None
    if name == "5ab": return [AL5a(P,pt()), AL5b(P,pt())], None
    if name == "5bb": return [AL5b(P,pt()), AL5b(P,pt())], None
    if name == "5a7a": return [AL5a(P,pt()), AL7a(P,pt(),ln())], None
    if name == "5a7b": return [AL5a(P,pt()), AL7b(P,pt(),ln())], None
    if name == "5b7a": return [AL5b(P,pt()), AL7a(P,pt(),ln())], None
    if name == "5b7b": return [AL5b(P,pt()), AL7b(P,pt(),ln())], None
    if name == "7aa": return [AL7a(P,pt(),ln()), AL7a(P,pt(),ln())], None
    if name == "7ab": return [AL7a(P,pt(),ln()), AL7b(P,pt(),ln())], None
    if name == "7bb": return [AL7b(P,pt(),ln()), AL7b(P,pt(),ln())], None
    if name == "5a10a":
        e1 = AL5a(P,pt()); L1=ln(); L2=ln(); return [e1, AL10a(P,L1,L2)], None
    if name == "7a10b":
        e1 = AL7a(P,pt(),ln()); L1=ln(); L2=ln(); return [e1, AL10b(P,L1,L2)], None
    if name == "8":   # Fa(P1) = Fb(P2) como puntos
        return eqeq(refa_pt(pt(),P), refb_pt(pt())), None
    if name == "9":   # Fa(L1) = Fb(L2) como rectas
        return eqeq(refa_ln(ln(),P), refb_ln(ln())), None
    # variantes
    if name == "8x":  return eqeq(refa_pt(pt(),P), refb_pt(pt()), (0,2)), None
    if name == "9x":  return eqeq(refa_ln(ln(),P), refb_ln(ln()), (0,2)), None
    raise KeyError(name)

def swap_ab_system(name, rng):
    """convencion a<->b: Fa pasa por P y Fb tangente, pero los roles de a/b en los
    alineamientos intercambiados (5a<->5b, 7a<->7b, 10a<->10b)."""
    t = {"5a":"5b","5b":"5a","7a":"7b","7b":"7a"}
    import re
    new = "".join(t.get(tok,tok) for tok in re.findall(r"\d+[ab]?", name)) if False else name
    return system(new, rng)

def mobius(rng):
    while True:
        a,b,c,d = [rng.randint(-5,5) for _ in range(4)]
        if a*d-b*c != 0 and c != 0 and d != 0: return a,b,c,d

mp = sp.Symbol("mp"); w = sp.Symbol("w")

def to_mp(e, gens, ctx):
    p = sp.Poly(sp.expand(e), *gens)
    return ctx.from_dict({mon:int(c) for mon,c in p.terms()})

def factors_of(eqs, elim, keep, ctx_gens):
    """resultant de las ecuaciones (gcd de resultantes de pares) respecto a elim; factores en keep"""
    gens = ctx_gens
    ctx = flint.fmpz_mpoly_ctx.get(gens, "lex")
    fl = [to_mp(e, [sp.Symbol(g) for g in gens], ctx) for e in eqs]
    rs = []
    for i in range(len(fl)):
        for j in range(i+1, len(fl)):
            rs.append(fl[i].resultant(fl[j], elim))
    # con >2 ecuaciones: gcd
    res = rs[0]
    for x in rs[1:]: res = res.gcd(x)
    c, facs = res.factor()
    out = []
    for f, mult in facs:
        out.append((f.degrees()[gens.index(keep)], mult))
    return sorted(out)

def analyse(name, seed, verbose=True):
    rng = random.Random(seed)
    eqs, special = system(name, rng)
    res = {"name": name, "seed": seed}
    if special == "u":
        e = eqs[0]; pu = sp.Poly(e, u)
        _, fl = sp.factor_list(e)
        res["u_factors"] = sorted((sp.Poly(f,u).degree(), mm) for f,mm in fl)
        return res
    # afin, eliminando u -> m
    res["aff_m"] = factors_of(eqs, "u", "m", ["u","m"])
    res["aff_u"] = factors_of(eqs, "m", "u", ["u","m"])
    # carta proyectiva para m y forma lineal generica
    a,b,c,d = mobius(rng)
    t = rng.randint(2,7)
    ee = []
    for e in eqs:
        deg = sp.Poly(e, m).degree()
        e2 = sp.expand(sp.cancel(sp.together(e.subs(m, (a*mp+b)/(c*mp+d))) * (c*mp+d)**deg))
        ee.append(sp.expand(e2.subs(mp, w - t*u)))
    res["proj_w"] = factors_of(ee, "u", "w", ["u","w"])
    return res

if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    seed = 1
    if "--seed" in sys.argv: seed = int(sys.argv[sys.argv.index("--seed")+1])
    names = args or list(AL)
    for n in names:
        t = time.time()
        r = analyse(n, seed)
        print(n, "AL=", AL.get(n), {k:v for k,v in r.items() if k not in ("name","seed")}, "%.1fs"%(time.time()-t), flush=True)

def spurious_check(name, seed):
    """True si el factor cuadratico del eliminante afin es 1+m^2 (m) / u^2+4 (u)."""
    rng = random.Random(seed); eqs, sp_ = system(name, rng)
    if sp_: return None
    out = {}
    for elim, keep in (("u","m"),("m","u")):
        gens=["u","m"]; ctx=flint.fmpz_mpoly_ctx.get(gens,"lex")
        fl=[to_mp(e,[sp.Symbol(g) for g in gens],ctx) for e in eqs]
        res=fl[0].resultant(fl[1],elim)
        for i in range(len(fl)):
            for j in range(i+1,len(fl)):
                if (i,j)!=(0,1): res=res.gcd(fl[i].resultant(fl[j],elim))
        _,facs=res.factor()
        want = ctx.from_dict({(0,2):1,(0,0):1}) if keep=="m" else ctx.from_dict({(2,0):1,(0,0):4})
        out[keep] = [(f.degrees()[gens.index(keep)],mm,(f==want or f==-want)) for f,mm in facs]
    return out

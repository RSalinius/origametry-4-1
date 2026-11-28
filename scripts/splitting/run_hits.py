import sys, json, glob, time, math; sys.path.insert(0,'scripts/splitting')
from analyze import *

def verdict(g):
    if g is None: return "no8"
    d = 8
    if g["irr_mod"] is None: return "reducible?"   # no se vio tipo (8)
    two_trans = g["cycle_d1"] is not None
    odd = g["odd_perm"] is not None
    # buscar tipo con un unico q-ciclo primo q<=5 y resto coprimo
    jordan = False
    for ct, cnt in g["types"]:
        pass
    return None

def verdict2(poly):
    d = 8
    irr = False; two = False; odd = False; jord = None
    for p in list(sp.primerange(5, 6000))[:300]:
        ct = cycle_type(poly, p)
        if ct is None: continue
        if ct == (8,): irr = True
        if ct == (1, 7): two = True
        if sum(k-1 for k in ct) % 2 == 1: odd = True
        for q in set(ct):
            if q in (2, 3, 5) and ct.count(q) == 1:
                others = [k for k in ct if k != q]
                L = 1
                for k in others: L = L*k//math.gcd(L, k)
                if L % q != 0: jord = q if jord is None or q > jord else jord
    sym = irr and two and odd and (jord is not None and jord >= 5 or False)
    return dict(irr=irr, twotrans=two, odd=odd, jordan_q=jord, S8=bool(irr and two and odd and jord == 5))

if __name__ == "__main__":
    hits = []
    for fn in glob.glob("scripts/data/splitting_ext_*_21.json"):
        fam = fn.split("splitting_ext_")[1].rsplit("_", 1)[0]
        for spec, has in json.load(open(fn)):
            hits.append((fam, spec, has))
    rows = []
    for fam, spec, has in hits:
        keep = ("t" if fam.startswith("AL6") else "m")
        if 8 not in has.get(keep, []):
            keep = "u"
        try:
            gs = []
            for seed in (31, 32):
                f, _ = factor8(fam, spec, seed=seed, keep=keep)
                p = f.get(keep)
                gs.append(verdict2(p) if p is not None else None)
            jr = jac_rank(fam, spec, keep)
        except Exception as ex:
            gs = ["ERR " + repr(ex)[:60]]; jr = None
        r = dict(fam=fam, spec=spec, keep=keep, galois=gs, jac=jr)
        rows.append(r)
        jj = (jr["ndraws"], jr["rank_monic"], jr["rank_modAff"], jr["rank_modPGL2"]) if jr else None
        print(fam, json.dumps(spec), keep, [g and g.get("S8") for g in gs if isinstance(g, dict)], jj, flush=True)
    json.dump(rows, open("scripts/data/splitting_candidates.json", "w"), default=str, indent=1)

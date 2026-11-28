import sys, json; sys.path.insert(0,'scripts/splitting')
from analyze import *

def geom(fam, spec, vals=None, seed=None):
    kind, eqs, slots = FAMS[fam]
    rng = Src(seed, vals)
    C = Ctx(kind, rng, spec.get("frame"))
    V = {}
    for s in slots:
        cond = spec.get(s)
        V[s] = C.point(cond, s) if slot_is_point(s) else C.line(cond, s)
    vec = []
    if kind == "tp": vec += [C.T.c, C.T.s, C.T.x0, C.T.y0]
    for s in slots:
        v = V[s]
        if slot_is_point(s): vec += [v[0], v[1]]
        else: vec += [v[0]/v[2], v[1]/v[2]]
    return vec, rng

def eff(fam, spec, seed=5):
    v0, rng = geom(fam, spec, seed=seed)
    base = rng.rec; h = sp.Rational(1, 2**100)
    cols = []
    for j in range(len(base)):
        vv = list(base); vv[j] += h
        v1, _ = geom(fam, spec, vals=vv)
        cols.append([(v1[i]-v0[i])/h for i in range(len(v0))])
    mp.mp.dps = 120
    A = mp.matrix([[mp.mpf(c[i].p)/mp.mpf(c[i].q) for c in cols] for i in range(len(v0))])
    # normalizar columnas
    S = mp.svd_r(A, compute_uv=False)
    S = [abs(x) for x in S]; smax = max(S)
    return sum(1 for x in S if x > smax*mp.mpf(10)**-18)

if __name__ == "__main__":
    rows = json.load(open("scripts/data/splitting_candidates.json"))
    for r in rows:
        try: r["eff"] = eff(r["fam"], r["spec"])
        except Exception as ex: r["eff"] = None
    json.dump(rows, open("scripts/data/splitting_candidates.json", "w"), default=str, indent=1)
    print("ok")

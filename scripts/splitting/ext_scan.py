import sys, json, time, itertools; sys.path.insert(0,'scripts/splitting')
from geo import *

def pool(fam):
    kind, eqs, slots = FAMS[fam]
    P = []   # (slot, cond)
    if kind == "tp":
        for fr in ("s0", "c0", "F12", "F2onA1", "V2onA1", "V2onD1", "F2onD1"): P.append(("frame", fr))
        pc = ["F1", "F2", "V1", "V2", "on:D1", "on:D2", "on:A1", "on:A2", "on:Par1", "on:Par2"]
        lc = ["D1", "D2", "A1", "A2", "th:F1", "th:F2", "th:V1", "th:V2", "par:D1", "perp:D1", "par:D2", "perp:D2"]
    else:
        pc = ["F", "V", "eq:P", "on:D", "on:A", "on:Par"]
        lc = ["D", "A", "th:F", "th:P", "th:V", "par:D", "perp:D"]
        P += [("P", c) for c in ("F", "V", "on:D", "on:A", "on:Par")]
    pts = [s for s in slots if s[0] == "Q"]; lns = [s for s in slots if s[0] in "ML"]
    for i, q in enumerate(pts):
        for c in pc: P.append((q, c))
        for q0 in pts[:i]: P.append((q, "eq:" + q0))
    for i, l in enumerate(lns):
        for c in lc: P.append((l, c))
        for l0 in lns[:i]:
            for k in ("eq:", "par:", "perp:"): P.append((l, k + l0))
        for q in pts:
            if slots.index(q) < slots.index(l): P.append((l, "th:" + q))
    return P

def run(fam, seed):
    P = pool(fam)
    specs = [{s: c} for s, c in P]
    for (s1, c1), (s2, c2) in itertools.combinations(P, 2):
        if s1 == s2: continue
        specs.append({s1: c1, s2: c2})
    hits = []; n = 0
    for sp_ in specs:
        key = {("frame" if k == "frame" else k): v for k, v in sp_.items()}
        try:
            d = degs_for(fam, sp_, seed)
        except KeyError:
            continue
        except Exception as ex:
            continue
        n += 1
        has = {k: [dd for dd, mu in v[0]] for k, v in d.items() if v[0] != "ZERO"}
        if any(8 in l for l in has.values()):
            hits.append((sp_, has))
    return n, hits

if __name__ == "__main__":
    fam = sys.argv[1]; seed = int(sys.argv[2])
    t0 = time.time()
    n, hits = run(fam, seed)
    print(fam, "seed", seed, "specs", n, "time %.0fs" % (time.time() - t0))
    for sp_, has in hits:
        print(json.dumps(sp_), has)
    json.dump([(sp_, has) for sp_, has in hits], open(f"scripts/data/splitting_ext_{fam}_{seed}.json", "w"))

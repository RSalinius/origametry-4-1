import sys, json, time; sys.path.insert(0,'scripts/splitting')
from geo import *

def build_specs(fam, cap=25):
    kind, eqs, slots = FAMS[fam]
    pts = [s for s in slots if s[0] == "Q"]; lns = [s for s in slots if s[0] in "ML"]
    S = []
    def add(**kw):
        S.append(kw)
    if kind == "tp":
        F = ["F1", "F2"]; Dl = ["D1", "D2"]; Al = ["A1", "A2"]
        for q in pts:
            for f in F: add(**{q: f})
        for fr in ("s0", "c0", "F12"): add(frame=fr)
        if len(pts) >= 2:
            add(**{pts[0]: "F1", pts[1]: "F2"}); add(**{pts[0]: "F2", pts[1]: "F1"})
            add(**{pts[0]: "F1", pts[1]: "F1"}); add(**{pts[0]: "F2", pts[1]: "F2"})
        for fr in ("s0", "c0"):
            for f in F: add(frame=fr, **{pts[0]: f})
        for l in lns:
            for c in ("D1", "D2", "th:F1", "th:F2"): add(**{l: c})
        for q in pts:
            for c in ("on:D1", "on:D2", "on:A1", "on:A2"): add(**{q: c})
        if len(lns) >= 2:
            add(**{lns[1]: "eq:" + lns[0]}); add(**{lns[1]: "par:" + lns[0]}); add(**{lns[1]: "perp:" + lns[0]})
        if len(pts) >= 2: add(**{pts[1]: "eq:" + pts[0]})
        for l in lns:
            for c in ("par:D1", "perp:D1", "par:D2", "perp:D2"): add(**{l: c})
    else:
        for q in pts:
            add(**{q: "F"}); add(**{q: "eq:P"})
        add(P="F"); add(P="V"); add(P="on:D"); add(P="on:A")
        if len(pts) >= 2:
            add(**{pts[0]: "F", pts[1]: "F"}); add(**{pts[0]: "eq:P", pts[1]: "eq:P"}); add(**{pts[0]: "F", pts[1]: "eq:P"}); add(**{pts[0]: "eq:P", pts[1]: "F"})
        add(P="F", **{pts[0]: "V"})
        for l in lns:
            for c in ("D", "A", "th:F", "th:P"): add(**{l: c})
        for q in pts:
            for c in ("on:D", "on:A", "on:Par", "V"): add(**{q: c})
        if len(lns) >= 2:
            add(**{lns[1]: "eq:" + lns[0]}); add(**{lns[1]: "par:" + lns[0]}); add(**{lns[1]: "perp:" + lns[0]})
        for l in lns:
            for c in ("par:D", "perp:D"): add(**{l: c})
    # sin duplicados
    seen = []; out = []
    for sp_ in S:
        k = json.dumps(sp_, sort_keys=True)
        if k not in seen: seen.append(k); out.append(sp_)
    return out[:cap]

def label(sp_): return ",".join(f"{k}={v}" for k, v in sp_.items())

if __name__ == "__main__":
    fams = sys.argv[1:] or list(FAMS)
    allres = {}
    for fam in fams:
        specs = build_specs(fam)
        print("=" * 20, fam, len(specs), "especializaciones", flush=True)
        rows = []
        for sp_ in specs:
            row = {"spec": sp_, "seeds": {}}
            for seed in (11, 12):
                t0 = time.time()
                try:
                    d = degs_for(fam, sp_, seed)
                    row["seeds"][seed] = {k: v[0] for k, v in d.items()}
                except Exception as ex:
                    row["seeds"][seed] = "ERR " + repr(ex)[:80]
            ks = list(row["seeds"].values())
            def key(v):
                return json.dumps(v)
            flag = any(isinstance(v, dict) and any(any(dd == 8 for dd, mu in lst) for lst in v.values() if isinstance(lst, list)) for v in ks)
            row["has8"] = flag
            rows.append(row)
            print(f"{label(sp_):38s} s11={ks[0]} | s12={ks[1]} {'<<< 8' if flag else ''}", flush=True)
        allres[fam] = rows
    json.dump(allres, open("scripts/data/splitting_scan_" + ("_".join(fams) if len(fams) < 3 else "all") + ".json", "w"), default=str, indent=1)

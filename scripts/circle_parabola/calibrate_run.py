import sys, json
sys.path.insert(0,"scripts/circle_parabola")
from calibrate import *
names = list(AL)
data = {}
for n in names:
    data[n] = {"AL": AL[n], "seeds": {}}
    for s in range(1,6):
        try:
            r = analyse(n, s)
        except OverflowError:
            data[n]['seeds'][s] = {'error':'overflow flint factor'}; continue
        if "u_factors" in r:
            data[n]["seeds"][s] = {"u_factors": r["u_factors"]}
            continue
        g = lambda L: max(d for d,_ in L)
        tot = lambda L: sum(d*mm for d,mm in L)
        data[n]["seeds"][s] = {"max_m": g(r["aff_m"]), "tot_m": tot(r["aff_m"]), "max_u": g(r["aff_u"]),
                               "max_w": g(r["proj_w"]), "tot_w": tot(r["proj_w"]), "aff_m": r["aff_m"], "proj_w": r["proj_w"]}
    try: sc = spurious_check(n, 1)
    except OverflowError: sc = 'overflow'
    data[n]["spurious_check_seed1"] = sc
    print(n, data[n]["AL"], {s:(v.get('max_m'),v.get('max_w'),v.get('tot_w')) for s,v in data[n]['seeds'].items()}, sc, flush=True)
json.dump(data, open("scripts/data/circle_parabola_calibration.json","w"), indent=1, default=int)

import sys, random
sys.path.insert(0,"scripts/circle_parabola")
from calibrate import *
def run(label, eqs):
    out = factors_of(eqs,"u","m",["u","m"]); out2=factors_of(eqs,"m","u",["u","m"])
    print(label, "m:",out, "u:",out2, flush=True)
for seed in (1,2):
    rng=random.Random(seed); r=lambda: rnd(rng)
    P=(r(),r()); pt=lambda:(r(),r()); ln=lambda:(r(),r(),r())
    print("seed",seed)
    L=ln(); Q1=pt(); Q2=pt(); L2=ln()
    run("7aa generico", [AL7a(P,Q1,L),AL7a(P,Q2,L2)])
    run("7aa misma L ", [AL7a(P,Q1,L),AL7a(P,Q2,L)])
    run("7aa mismo Q ", [AL7a(P,Q1,L),AL7a(P,Q1,L2)])
    run("7bb misma L ", [AL7b(P,Q1,L),AL7b(P,Q2,L)])
    run("5b7a generico", [AL5b(P,Q1),AL7a(P,Q2,L)])
    run("5b7a Q igual ", [AL5b(P,Q1),AL7a(P,Q1,L)])
    run("5b7b Q igual ", [AL5b(P,Q1),AL7b(P,Q1,L)])

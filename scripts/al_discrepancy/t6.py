"""Identifica los puntos espurios (carta pendiente): Fa y Fb isotropicas? pasan por el punto de AL3a / AL6b?"""
import sys,random,itertools; sys.path.insert(0,"scripts/al_discrepancy")
from lib import *
I=sp.I
for name,npts in [("AL3a6b5b7a",4),("AL3a6b7aa",4),("AL3a6b7ab",4),("AL3ab7ab",4),("AL3a6b5a7b",4)]:
    rng=random.Random(1); eqs=build(name,"slope",rng)
    # puntos: se regeneran con la misma semilla
    rng=random.Random(1); r=lambda: rng.choice([i for i in range(-9,10) if i])
    # el orden de generacion de datos: P() -> (r(),r(),1), Ln() -> (r(),r(),r()), segun alineamientos
    # reconstruimos por llamada directa a build con pidx identidad: P0 = primer punto pedido (alineamiento 3)
    print(name)
    sols=[]
    for sa,sb in itertools.product([I,-I],[I,-I]):
        # Fa: Y = determinado por eq lineal 1 (3a): X=sa
        e=[sp.expand(q.subs({X:sa,Z:sb})) for q in eqs]
        # resolver Y,W
        S=sp.solve([x for x in e],[Y,W],dict=True)
        print("  X=%s Z=%s ->"%(sa,sb),S)

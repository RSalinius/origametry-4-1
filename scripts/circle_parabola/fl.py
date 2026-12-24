"""Utilidades flint para el modelo circulo-parabola."""
import sys; sys.path.insert(0,'scripts/circle_parabola')
from cp_model import *
import flint
def to_fl(expr, gens, ctx, cls=flint.fmpz_mpoly):
    p=sp.Poly(sp.expand(expr),*gens)
    r=ctx.from_dict({mon:int(c) for mon,c in p.terms()}) if cls is flint.fmpz_mpoly else None
    return r

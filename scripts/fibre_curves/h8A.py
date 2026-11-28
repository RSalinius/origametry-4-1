import sys, json, time; sys.path.insert(0,'scripts/splitting'); sys.path.insert(0,'scripts/fibre_curves')
from sysA import *
from flint import fmpz_mpoly_ctx
names=['m','u','p1','p2','a1','a2','b1','b2']
ctx=fmpz_mpoly_ctx.get(tuple(names),'lex')
def tof(e):
    P_=sp.Poly(sp.expand(e),*sp.symbols(names)); den=1
    import math
    for _,c in P_.terms():
        q=sp.Rational(c).q; den=den*q//math.gcd(den,q)
    return ctx.from_dict({k:int(sp.Rational(c)*den) for k,c in P_.terms()})
f=tof(e1); g=tof(e2)
t0=time.time()
r=f.resultant(g,'u'); print('res',time.time()-t0)
c,fs=r.factor()
for fac,mu in fs:
    print(mu, fac.degrees(), len(fac.to_dict()))
# pick degree 8 in m
for fac,mu in fs:
    if fac.degrees()[0]==8:
        d=fac.to_dict()
        json.dump({str(k):int(v) for k,v in d.items()},open('scripts/data/fibre_curves_H8A_raw.json','w'))
        print('saved',len(d))

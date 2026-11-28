import sys, json, random, time
sys.path.insert(0, "scripts/circle_parabola")
from cp_model import *
from triage import maxfac
import flint, sympy as sp

def cycle_types(coefs, nprimes=300):
    d=len(coefs)-1
    out={}
    cnt=0
    for p in sp.primerange(11, 100000):
        if cnt>=nprimes: break
        if coefs[-1] % p == 0: continue
        f=flint.nmod_poly([c % p for c in coefs[::-1]], p)
        c,facs=f.factor()
        if any(e>1 for _,e in facs): continue
        cnt+=1
        ct=tuple(sorted(fa.degree() for fa,_ in facs))
        out.setdefault(ct,[]).append(p)
    return out

def qcycle(ct, q):
    return sum(1 for l in ct if l%q==0)==1 and q in ct

def analyse(cts, d):
    r={"d":d,"ntypes":len(cts)}
    r["irreducible_p"]=next((v[0] for k,v in cts.items() if k==(d,)),None)
    r["dm1_p"]=next((v[0] for k,v in cts.items() if k==(1,d-1)),None)
    r["transposition_like"]=None
    qs=[q for q in sp.primerange(2,d-2)]  # primos q<=d-3
    r["jordan"]={}
    for q in qs:
        for k,v in cts.items():
            if qcycle(k,q): r["jordan"][q]=(v[0],list(k)); break
    r["odd"]=next(((v[0],list(k)) for k,v in cts.items() if (d-len(k))%2==1),None)
    r["has57"]=[l for l in (5,7) if any(l in k for k in cts)]
    # ordenes: primos que aparecen en longitudes de ciclo
    r["primes_in_cycle_lengths"]=sorted({q for k in cts for l in k for q in sp.primefactors(l)})
    prim = (r["dm1_p"] is not None) or sp.isprime(d)
    r["primitive_cert"]=prim
    r["SD_cert"]= bool(r["irreducible_p"] and prim and r["jordan"] and r["odd"])
    r["types_sample"]=sorted([list(k) for k in cts])[:12]
    return r

if __name__=="__main__":
    name=sys.argv[1]
    res=[]
    for seed in (21,22,23):
        rng=random.Random(seed)
        vals=[rnd(rng,12) for _ in range(NPAR[name])]
        e1,e2=build(name,vals)
        b,ds,tt=maxfac(e1,e2,u,m)
        pol=sp.Poly(b,m); coefs=[int(c) for c in pol.all_coeffs()]
        irr=[(sp.Poly(f,m).degree(),mm) for f,mm in sp.factor_list(sp.resultant(e1,e2,u),m)[1]]
        cts=cycle_types(coefs)
        a=analyse(cts,pol.degree()); a["seed"]=seed; a["factors"]=irr; a["vals"]=vals
        res.append(a)
        print(name,seed,"d=",a["d"],"factors",irr,"irr_p",a["irreducible_p"],"(d-1,1)_p",a["dm1_p"],"jordan",a["jordan"],"odd",a["odd"],"primes_cycles",a["primes_in_cycle_lengths"],"S_d cert",a["SD_cert"],flush=True)
    json.dump(res,open(f"scripts/data/circle_parabola_galois_{name}.json","w"),indent=1)

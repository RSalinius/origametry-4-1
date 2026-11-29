import sys, itertools
sys.path.insert(0,'scripts/circle_parabola')
from invert import *
def analyze(name):
    names,ctx,R,facs=resultant_fl(name)
    f=[f for f,e in facs if f.degrees()[1]==8][0]
    d=f.to_dict()
    pn=names[2:]
    n=len(pn)
    # coefficient in m^k
    maxdeg=[0]*n; conf=set()
    coefs={}
    for mon,c in d.items():
        k=mon[1]; e=mon[2:]
        coefs.setdefault(k,[]).append((e,int(c)))
        for i in range(n):
            maxdeg[i]=max(maxdeg[i],e[i])
        for i in range(n):
            for j in range(i+1,n):
                if e[i]>0 and e[j]>0: conf.add((i,j))
    ok=[i for i in range(n) if maxdeg[i]<=1]
    print(name,'params',pn,'maxdeg',dict(zip(pn,maxdeg)),'nterms',len(d))
    best=[]
    for r in range(len(ok),0,-1):
        for B in itertools.combinations(ok,r):
            if all((i,j) not in conf for i,j in itertools.combinations(B,2)):
                best.append(B)
        if best: break
    print(' max affine-linear blocks (k=%d):'%(len(best[0]) if best else 0),[[pn[i] for i in B] for B in best])
    # leading coeff & m^k presence
    for k in range(9):
        c=coefs.get(k,[])
        print('  m^%d'%k,'nterms',len(c),'vars',sorted({pn[i] for e,_ in c for i in range(n) if e[i]}))
for nm in sys.argv[1:]: analyze(nm)

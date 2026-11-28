import sys, json, random, itertools
sys.path.insert(0,'scripts/circle_parabola')
from invert import *
from fractions import Fraction
name=sys.argv[1]
names,ctx,R,facs=resultant_fl(name)
R=[f for f,e in facs if f.degrees()[1]==8][0]
pn=names[2:]
print(name,'params',pn,'degrees',R.degrees())
out={'axiom':name,'params':pn,'degrees_R':[int(x) for x in R.degrees()],'ranks':[]}
for seed in (11,12,13):
    rng=random.Random(seed)
    th={s:rng.choice([-1,1])*rng.randint(1,9) for s in pn}
    c=mcoeffs(R,th)
    J=[]
    for s in pn:
        dc=mcoeffs(R.derivative(s),th)
        J.append([sp.Rational(dc[i]*c[8]-c[i]*dc[8], c[8]**2) for i in range(8)])
    M=sp.Matrix(J)
    rk=M.rank(); print(' seed',seed,'lead',c[8],'rank',rk,'of',len(pn),'params / 8 coeffs',flush=True)
    out['ranks'].append(rk)
    if seed==11 and len(pn)>8:
        # cortes de 2 parametros que conservan rango 8
        good=[]
        for pair in itertools.combinations(range(len(pn)),2):
            keep=[i for i in range(len(pn)) if i not in pair]
            if M.extract(keep,list(range(8))).rank()==8: good.append([pn[i] for i in pair])
        print(' cuts (fixed pairs) keeping rank 8:',len(good),good[:12]); out['good_cuts']=good
json.dump(out,open(f'scripts/data/circle_parabola_invert_jac_{name}.json','w'),indent=1)

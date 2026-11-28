"""Cortes (2 condiciones) de AL3a6b7bb. Uso:
  slices_7bb.py dom [cut ...]   -> eliminante, grados, rango jacobiano exacto
  (monodromia: slices_mono.py)"""
import re, sys, json, random, time, pickle, os
sys.path.insert(0,'scripts/circle_parabola')
from cp_model import *
import flint
from fractions import Fraction

BASE='p1 p2 q1 q2 a1 b1 r1 r2 a2 b2'.split()
p1,p2,q1,q2,a1,b1,r1,r2,a2,b2=sp.symbols(BASE)
S=dict(zip(BASE,sp.symbols(BASE)))
cr=lambda A,B:(A[1]*B[2]-A[2]*B[1],A[2]*B[0]-A[0]*B[2],A[0]*B[1]-A[1]*B[0])
P=(p1,p2);Q1=(q1,q2);Q2=(r1,r2);F=(0,1)
H=lambda X:(X[0],X[1],1)
thru=lambda a,X:(a,1,-(a*X[0]+X[1]))   # recta de pendiente-param a por X, b=1
# cada corte: (sub dict, L1, L2)
CUTS={
 'Q1=F':({q1:0,q2:1},None,None),
 'Q2=F':({r1:0,r2:1},None,None),
 'P=F':({p1:0,p2:1},None,None),
 'Q1=P':({q1:p1,q2:p2},None,None),
 'Q2=P':({r1:p1,r2:p2},None,None),
 'Q1=Q2':({r1:q1,r2:q2},None,None),
 'P=O':({p1:0,p2:0},None,None),
 'Q1=O':({q1:0,q2:0},None,None),
 'M1=dir':({a1:0,b1:1},None,None),
 'M2=dir':({a2:0,b2:1},None,None),
 'M1=M2':({a2:a1,b2:b1},None,None),
 'M1=axis':({},(1,0,0),None),
 'M1F,M2F':({b1:-1,b2:-1},None,None),
 'Q1,Q2 on dir':({q2:-1,r2:-1},None,None),
 'Q1,Q2 on axis':({q1:0,r1:0},None,None),
 'M1||M2,M1F':({b1:-1,a2:-a1*b2},None,None),
 'Pax,Q1dir':({p1:0,q2:-1},None,None),
 'M1P,M2P':({},thru(a1,P),thru(a2,P)),
 'M1Q1,M2Q2':({},thru(a1,Q1),thru(a2,Q2)),
 'M1=PQ1':({},cr(H(P),H(Q1)),None),
 'M1=Q1Q2':({},cr(H(Q1),H(Q2)),None),
 'M1=FQ1':({},cr(H(F),H(Q1)),None),
 'Q1,Q2 on par':({q2:q1**2/4,r2:r1**2/4},None,None),
 'Q1ax,Q2dir':({q1:0,r2:-1},None,None),
 'Pax,Q1ax':({p1:0,q1:0},None,None),
 'Pdir,Q1dir':({p2:-1,q2:-1},None,None),
 'M1=dir,M2F':({a1:0,b1:1,b2:-1},None,None) if False else ({a1:0,b1:1},None,None),
 'M1=dir,Q1=F':({a1:0,b1:1,q1:0,q2:1},None,None),  # 4 cond. (control, no usado)
 'Q1F? M1 thruP':({q1:0,q2:1},thru(a1,P),None),   # 3 cond: control
 'Pax,M1P':({p1:0},thru(a1,P),None),
 'M1=dir,M2P':({a1:0,b1:1},None,thru(a2,P)),
 'M1F,Q1F':({b1:-1,q1:0,q2:1},None,None),
}
CUTS.pop('M1=dir,Q1=F');CUTS.pop('Q1F? M1 thruP');CUTS.pop('M1F,Q1F')
CUTS['M1=dir,M2P']=({a1:0,b1:1},None,thru(a2,P))  # 2 (M1=dir) + 1 (M2 por P) = 3 cond: se descarta
CUTS.pop('M1=dir,M2P')
CUTS['M1=dir,M2||']=({a1:0,b1:1,a2:0},None,None)  # M1=dir (2) + M2 horizontal (1)=3, descarta
CUTS.pop('M1=dir,M2||')
CUTS['Pax,M1P']=({p1:0},thru(a1,P),None)

CUTS.update({
 'Q1dir,Q2par':({q2:-1,r2:r1**2/4},None,None),
 'Q1ax,Q2par':({q1:0,r2:r1**2/4},None,None),
 'Q1,Q2 on y=1':({q2:1,r2:1},None,None),
 'Q1,Q2 on x=1':({q1:1,r1:1},None,None),
 'M1=FQ2':({},cr(H(F),H(Q2)),None),
 'M1=PQ2':({},cr(H(P),H(Q2)),None),
 'Ppar,Q1dir':({p2:p1**2/4,q2:-1},None,None),
 'Ppar,Q1par':({p2:p1**2/4,q2:q1**2/4},None,None),
 'Pdir,Q1ax':({p2:-1,q1:0},None,None),
 'M1Q2,M2Q1':({},thru(a1,Q2),thru(a2,Q1)),
 'M1Q1,M2Q1':({},thru(a1,Q1),thru(a2,Q1)),
 'M1Q1,Q1dir':({q2:-1},thru(a1,Q1),None),
 'Q1,Q2 on y=-2':({q2:-2,r2:-2},None,None),
 'Q1dir,Q2 y=1':({q2:-1,r2:1},None,None),
 'M1=Q1Q2,Q1=Q2dir':({},cr(H(Q1),H(Q2)),None),
 'Q1dir,Q2 on x=1':({q2:-1,r1:1},None,None),
 'Q1 dir,Q2 O':({q2:-1,r1:0,r2:0},None,None),
})
CUTS.pop('Q1dir,Q2 on x=1');CUTS.pop('Q1 dir,Q2 O');CUTS.pop('M1=Q1Q2,Q1=Q2dir')

def build(cut):
    sub,L1,L2=CUTS[cut]
    L1=L1 or (a1,b1,1); L2=L2 or (a2,b2,1)
    L1=tuple(sp.sympify(x) for x in L1); L2=tuple(sp.sympify(x) for x in L2)
    e1=AL7b(P,Q1,L1); e2=AL7b(P,Q2,L2)
    e1=sp.expand(e1.subs(sub,simultaneous=True)); e2=sp.expand(e2.subs(sub,simultaneous=True))
    used=(e1.free_symbols|e2.free_symbols)
    free=[s for s in sp.symbols(BASE) if s in used]
    return free,e1,e2

def eliminant(cut):
    free,e1,e2=build(cut)
    names=['u','m']+[str(s) for s in free]
    ctx=flint.fmpz_mpoly_ctx.get(names,'lex')
    gens=[u,m]+free
    cv=lambda e: ctx.from_dict({mon:int(c) for mon,c in sp.Poly(sp.expand(sp.numer(sp.together(e))),*gens).terms()})
    R=cv(e1).resultant(cv(e2),'u')
    cont,facs=R.factor()
    return names,ctx,[(f,e) for f,e in facs]

def mcoeffs(Fp,theta,d):
    G=Fp.subs(theta); out=[0]*(d+1)
    for mon,c in G.to_dict().items(): out[mon[1]]+=int(c)
    return out

def rank_exact(R,pn,d,seed):
    rng=random.Random(seed)
    for _ in range(20):
        th={s:rng.choice([-1,1])*rng.randint(1,9) for s in pn}
        c=mcoeffs(R,th,d)
        if c[d]!=0: break
    rows=[]
    for s in pn:
        dc=mcoeffs(R.derivative(s),th,d)
        rows.append([Fraction(dc[i]*c[d]-c[i]*dc[d],c[d]**2) for i in range(d)])
    M=flint.fmpq_mat(len(pn),d,[flint.fmpq(x.numerator,x.denominator) for r in rows for x in r])
    return M.rank()

if __name__=="__main__":
    want=sys.argv[2:] or list(CUTS)
    out={}
    for cut in want:
        t0=time.time()
        try:
            names,ctx,facs=eliminant(cut)
        except Exception as ex:
            print(cut,'ERROR',repr(ex),flush=True); continue
        info=[(int(f.degrees()[1]),e) for f,e in facs]
        cand=[f for f,e in facs if f.degrees()[1]>2 or (f.degrees()[1]>0 and str(f)!='m^2 + 1')]
        # excluir (1+m^2)
        main=[(f,e) for f,e in facs if f.degrees()[1]>0 and not (f.degrees()[1]==2 and len(f.to_dict())==2)]
        pn=names[2:]
        rec={'names':names,'m_degrees_of_factors':info,'n_free':len(pn)}
        if main:
            f=max(main,key=lambda t:t[0].degrees()[1])[0]
            d=int(f.degrees()[1]); rec['deg']=d
            rec['ranks']=[rank_exact(f,pn,d,s) for s in (11,12)]
            pickle.dump((names,{k:int(v) for k,v in f.to_dict().items()},d),open(f'scripts/data/circle_parabola_7bb_slices_R_{re.sub('[^A-Za-z0-9]','_',cut)}.pkl','wb'))
            rec['pkl']=f'scripts/data/circle_parabola_7bb_slices_R_{re.sub('[^A-Za-z0-9]','_',cut)}.pkl'
        rec['t']=round(time.time()-t0,1)
        out[cut]=rec
        print(cut,json.dumps(rec),flush=True)

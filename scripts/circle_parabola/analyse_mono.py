import sys,json; sys.path.insert(0,'scripts/circle_parabola')
from mono import *
name=sys.argv[1]; seed=sys.argv[2]; fix=json.loads(sys.argv[3]) if len(sys.argv)>3 else {}
d=json.load(open(f'scripts/data/circle_parabola_invert_mono_{name}_{seed}.json'))
names,ctx,R,facs=resultant_fl(name,fix); R=[f for f,e in facs if f.degrees()[1]==8][0]; S=Sys(R,names)
sols=np.array([[complex(a,b) for a,b in s] for s in d['sols']]); c0=np.array([complex(a,b) for a,b in d['c0']])
res=[];v8=[]
for s in sols:
    F,JF,V=S.F(s,c0); res.append(np.linalg.norm(F)/ (np.linalg.norm(V)+1e-300)); v8.append(abs(V[8]))
D=np.abs(sols[:,None,:]-sols[None,:,:]).max(axis=2)+np.eye(len(sols))*1e9
nreal=sum(1 for s in sols if np.abs(s.imag).max()<1e-7*(1+np.abs(s).max()))
mx=np.abs(sols).max(axis=1)
perms=d['perms']
# ciclos de las permutaciones parciales (sobre soluciones conocidas en el momento)
def cyc(p):
    seen=set();L=[]
    for i in range(len(p)):
        if i in seen or p[i]<0: continue
        j=i;n=0;ok=True;path=[]
        while j not in seen:
            seen.add(j);path.append(j);j=p[j]
            if j<0: ok=False;break
            n+=1
        if ok and j==i: L.append(n)
    return sorted(L)
print(name,'N=',len(sols),'max rel residual %.2e'%max(res),'min |V8| %.2e'%min(v8),'min pair dist %.2e'%D.min(),'n_real',nreal,'max|theta| %.1f median %.1f'%(mx.max(),np.median(mx)))

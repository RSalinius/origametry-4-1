"""Monodromia numerica (numpy) de Phi: theta -> octica monica. Cuenta la fibra generica y genera permutaciones."""
import sys, time, random, json, numpy as np
sys.path.insert(0,'scripts/circle_parabola')
from invert import *

class Sys:
    def __init__(self, R, names, d=8):
        self.n=len(names)-2; self.d=d
        D=R.to_dict()
        mons=list(D.keys())
        self.mi=np.array([int(mn[1]) for mn in mons],dtype=int); self.E=np.array([[int(x) for x in mn[2:]] for mn in mons],dtype=int)
        self.cf=np.array([float(D[mn]) for mn in mons])
        self.emax=int(self.E.max())
        self.B=np.zeros((d+1,len(mons)))
        self.B[self.mi,np.arange(len(mons))]=1
        self.nt=len(mons)
    def pw(self,th):
        T=np.ones((self.emax+1,self.n),dtype=complex)
        for e in range(1,self.emax+1): T[e]=T[e-1]*th
        return T
    def V(self,th):
        T=self.pw(th); mon=self.cf.astype(complex)
        for k in range(self.n): mon=mon*T[self.E[:,k],k]
        return self.B@mon
    def VJ(self,th):
        T=self.pw(th); n=self.n
        cols=[T[self.E[:,k],k] for k in range(n)]
        mon=self.cf.astype(complex)
        for k in range(n): mon=mon*cols[k]
        V=self.B@mon
        J=np.zeros((self.d+1,n),dtype=complex)
        for k in range(n):
            mk=self.cf.astype(complex)*self.E[:,k]
            for j in range(n):
                if j==k: mk=mk*T[np.maximum(self.E[:,j]-1,0),j]
                else: mk=mk*cols[j]
            J[:,k]=self.B@mk
        return V,J
    def cvec(self,th):
        V=self.V(th); return V[:self.d]/V[self.d]
    def F(self,th,c):
        V,J=self.VJ(th); d=self.d
        F=V[:d]-c*V[d]
        JF=J[:d]-np.outer(c,J[d])
        return F,JF,V
    def track(self,th,ca,cb,tol=1e-9):
        t=0.0; h=0.02; dc=cb-ca; nsteps=0
        while t<1:
            h=min(h,1-t)
            def vel(th,t):
                c=ca+t*dc; F,JF,V=self.F(th,c)
                return np.linalg.solve(JF,dc*V[self.d])  # dF/dt = -dc*V8 => dth = -J^-1 dF/dt
            try:
                k1=vel(th,t);k2=vel(th+h/2*k1,t+h/2);k3=vel(th+h/2*k2,t+h/2);k4=vel(th+h*k3,t+h)
                p=th+h/6*(k1+2*k2+2*k3+k4)
                c=ca+(t+h)*dc; ok=False
                for it in range(4):
                    F,JF,V=self.F(p,c)
                    dx=np.linalg.solve(JF,F); p=p-dx
                    if np.linalg.norm(dx)<tol*(1+np.linalg.norm(p)): ok=True;break
                if ok and np.linalg.norm(p-th)<0.5*(1+np.linalg.norm(th)):
                    th=p;t+=h;h*=1.6
                else: h/=2
            except np.linalg.LinAlgError: h/=2
            nsteps+=1
            if h<1e-12 or nsteps>20000: return None
        return th

def monodromy(S, th0, rng, maxloops=400, stable=30, tlimit=540, verbose=True):
    c0=S.cvec(th0); sols=[th0]; perms=[]
    t0=time.time(); since=0
    def find(x):
        for i,s in enumerate(sols):
            if np.linalg.norm(s-x)<1e-6*(1+np.linalg.norm(s)): return i
        return -1
    for loop in range(maxloops):
        sc=np.abs(c0)+1
        c1=c0+sc*(rng.normal(size=8)+1j*rng.normal(size=8))*0.7
        c2=c0+sc*(rng.normal(size=8)+1j*rng.normal(size=8))*0.7
        new=0; perm=[]
        for i in range(len(sols)):
            x=sols[i]
            for a,b in ((c0,c1),(c1,c2),(c2,c0)):
                x=S.track(x,a,b) if x is not None else None
            if x is None: perm.append(-1); continue
            j=find(x)
            if j<0: sols.append(x); j=len(sols)-1; new+=1
            perm.append(j)
        perms.append(perm)
        since = 0 if new else since+1
        if verbose: print(f"loop {loop} N={len(sols)} new={new} t={time.time()-t0:.0f}s",flush=True)
        if since>=stable or time.time()-t0>tlimit: break
    return sols,perms,c0

"""Rango del jacobiano parametros -> potencias p_1..p_d de las raices del factor maximo (en m).
Mod Aff1: rank([G|T_aff]) - rank(T_aff); mod PGL2: anadir r->r+eps r^2."""
import sys, json, random
sys.path.insert(0,"scripts/circle_parabola")
from cp_model import *
import mpmath as mp, sympy as sp
mp.mp.dps = 60

def run(name, seed):
    rng=random.Random(seed)
    n=NPAR[name]
    S=sp.symbols("s0:%d"%n)
    vals=[rnd(rng,12) for _ in range(n)]
    E1,E2=build(name,list(S))
    sub=dict(zip(S,vals))
    e1=E1.subs(sub); e2=E2.subs(sub)
    res=sp.resultant(e1,e2,u)
    best=max((f for f,_ in sp.factor_list(res,m)[1]), key=lambda f: sp.Poly(f,m).degree())
    pol=sp.Poly(best,m); d=pol.degree()
    roots=mp.polyroots([mp.mpf(int(c)) for c in pol.all_coeffs()],maxsteps=500,extraprec=400)
    F=sp.lambdify((m,u)+S,[E1,E2],"mpmath")
    Jx=sp.lambdify((m,u)+S,sp.Matrix([E1,E2]).jacobian([m,u]),"mpmath")
    Js=sp.lambdify((m,u)+S,sp.Matrix([E1,E2]).jacobian(list(S)),"mpmath")
    sv=[mp.mpf(v) for v in vals]
    pts=[]
    p1=sp.lambdify((u,),e1.subs(m,sp.Symbol("mm")),"mpmath") if False else None
    for r in roots:
        # u candidatos: raices de e1(r,u)
        pu=sp.Poly(e1,u); 
        coeffs=[sp.lambdify(m,c,"mpmath")(r) for c in pu.all_coeffs()]
        cand=mp.polyroots(coeffs,maxsteps=500,extraprec=400)
        bu=min(cand,key=lambda uu: abs(F(r,uu,*sv)[1]))
        x=mp.matrix([r,bu])
        for _ in range(8):
            f=mp.matrix(F(x[0],x[1],*sv)); J=mp.matrix(Jx(x[0],x[1],*sv))
            x=x-mp.lu_solve(J,f)
        f=mp.matrix(F(x[0],x[1],*sv)); assert max(abs(f[0]),abs(f[1]))<mp.mpf(10)**-40, f
        pts.append(x)
    G=mp.matrix(d+1,n)  # filas k=1..d+1
    for x in pts:
        J=mp.matrix(Jx(x[0],x[1],*sv)); Jsm=mp.matrix(Js(x[0],x[1],*sv))
        dx=-(J**-1)*Jsm
        for k in range(1,d+2):
            for j in range(n):
                G[k-1,j]+= k*x[0]**(k-1)*dx[0,j]
    p=[sum(x[0]**k for x in pts) for k in range(0,d+2)]  # p_0=d
    def tvec(shift,pw): return [k*p[k-1+shift+ (0 if pw else 0)] for k in range(1,d+1)]
    t_tr=[k*p[k-1] for k in range(1,d+1)]
    t_sc=[k*p[k] for k in range(1,d+1)]
    t_sp=[k*p[k+1] for k in range(1,d+1)]
    Gd=G[:d,:]
    def rank(M,tol=mp.mpf(10)**-25):
        sv_=mp.svd_c(M,compute_uv=False)
        s=sorted([abs(v) for v in sv_],reverse=True)
        mx=s[0]
        return sum(1 for v in s if v>tol*mx), [mp.nstr(v/mx,3) for v in s]
    def hcat(A,cols):
        M=mp.matrix(A.rows,A.cols+len(cols))
        for i in range(A.rows):
            for j in range(A.cols): M[i,j]=A[i,j]
        for c,col in enumerate(cols):
            for i in range(A.rows): M[i,A.cols+c]=col[i]
        return M
    rk0,s0=rank(Gd)
    rkA,sA=rank(hcat(Gd,[t_tr,t_sc])); rkT,_=rank(hcat(mp.matrix(d,1),[t_tr,t_sc]))
    rkP,sP=rank(hcat(Gd,[t_tr,t_sc,t_sp])); rkTP,_=rank(hcat(mp.matrix(d,1),[t_tr,t_sc,t_sp]))
    out={"axiom":name,"seed":seed,"d":d,"nparams":n,"rank_monic":rk0,"rank_mod_Aff1":rkA-rkT,"dim_mod_Aff1":d-2,
         "rank_mod_PGL2":rkP-rkTP,"dim_mod_PGL2":d-3,"orbit_rank_aff":rkT,"orbit_rank_pgl":rkTP,"sv_monic":s0}
    return out

if __name__=="__main__":
    name=sys.argv[1]; outs=[]
    for seed in (31,32):
        o=run(name,seed); outs.append(o)
        print({k:v for k,v in o.items() if k!="sv_monic"},"\n  sv:",o["sv_monic"],flush=True)
    json.dump(outs,open(f"scripts/data/circle_parabola_dominance_{name}.json","w"),indent=1)

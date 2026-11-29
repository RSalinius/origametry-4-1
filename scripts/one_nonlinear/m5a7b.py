import sys; sys.path.insert(0,'scripts')
import sympy as sp
from al6ab5a7b_slices import *
M=build_M()
for k in range(9):
    for j in range(5):
        e=M[k,j]
        if e==0: print(k,Lv[j],0); continue
        P=sp.Poly(e,*N)
        print(k,Lv[j],'deg',P.total_degree(),'dg',[P.degree(v) for v in N],'nterms',len(P.terms()))

import sys; sys.path.insert(0,'scripts')
import sympy as sp
import al6ab5a7b_slices as B7, al6ab5a7a_dedekind as A7
for nm,mod in (('5a7b',B7),('5a7a',A7)):
    M=mod.build_M(); Lv=mod.Lv; N=[mod.c,mod.s,mod.x0,mod.y0]
    print(nm)
    for k in (0,7,8):
        print(' u^%d'%k,{str(Lv[j]):sp.factor(M[k,j]) for j in range(5) if M[k,j]!=0})
    # rank generic of M(N) and kernel dim
    import random
    sub={v:random.randint(2,50) for v in N}
    print(' rank M(N) generic =',M.subs(sub).rank())

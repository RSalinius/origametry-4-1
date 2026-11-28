import sys; sys.path.insert(0,'scripts/splitting')
from lib import *
import sympy as sp
p1,p2,a1,a2,b1,b2=sp.symbols('p1 p2 a1 a2 b1 b2')
D=(0,1,1)
P=(p1,p2)
e1=cp_eq("7a",P,Q=(a1,a2),M=D)
e2=cp_eq("7b",P,Q=(b1,b2),M=D)
if __name__=="__main__":
    e1=sp.expand(e1);e2=sp.expand(e2)
    print(sp.Poly(e1,m,u).degree_list(), sp.Poly(e2,m,u).degree_list())
    print(sp.factor(e1)); print(sp.factor(e2))

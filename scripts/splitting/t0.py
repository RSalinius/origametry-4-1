import sys; sys.path.insert(0,'scripts/splitting')
from lib import *
import random
rng=random.Random(1)
r=lambda: rng.choice([-7,-5,-4,-3,-2,-1,1,2,3,4,5,6,7,9])
T=TP(2,3,r(),r())
def rp(): return (r(),r())
def rl(): return (r(),r(),r())
for name,eqs in [
 ("5ab",lambda:(tp_eq("5a",T,Q=rp()),tp_eq("5b",T,Q=rp()))),
 ("7aa",lambda:(tp_eq("7a",T,Q=rp(),M=rl()),tp_eq("7a",T,Q=rp(),M=rl()))),
 ("7ab",lambda:(tp_eq("7a",T,Q=rp(),M=rl()),tp_eq("7b",T,Q=rp(),M=rl()))),
 ("7a10a",lambda:(tp_eq("7a",T,Q=rp(),M=rl()),tp_eq("10a",T,L1=rl(),L2=rl()))),
 ("7a10aS",lambda:(tp_eq("7a",T,Q=rp(),M=rl()),tp_eq("10aS",T,L1=rl(),L2=rl()))),
 ("5a7a",lambda:(tp_eq("5a",T,Q=rp()),tp_eq("7a",T,Q=rp(),M=rl()))),
 ("5a7b",lambda:(tp_eq("5a",T,Q=rp()),tp_eq("7b",T,Q=rp(),M=rl()))),
]:
    e1,e2=eqs()
    for el,ke in ((u,t),(t,u)):
        f=eliminate(e1,e2,el,ke); print(name,ke,degs(f),flush=True)

import sys; sys.path.insert(0,'scripts/splitting')
from geo import *
for fam in FAMS:
    for seed in (1,2,3,4):
        d=degs_for(fam,{},seed)
        print(fam,seed,{k:v[0] for k,v in d.items()},flush=True)

import json,glob,sys
seed=sys.argv[1] if len(sys.argv)>1 else '1'
rows={tuple(sorted(r['toks'])):r for f in glob.glob(f'../data/census_part_s{seed}_*.jsonl') for l in open(f) for r in [json.loads(l)]}
K=[('6a 6b 4a',5),('6a 6b 5a 5a',5),('6a 6b 5a 5b',10),('6a 6b 5a 7a',10),('6a 6b 5a 7b',12),('6a 6b 9',8),('6a 6b 7a 7a',11),('6a 6b 7a 7b',15),('6a 6b 7a 10a',14),('4a 4b',3),('3a 3b 9',4),
('3a 6b 4b',3),('3a 6b 5a 5a',4),('3a 6b 5a 5b',6),('3a 6b 5a 7a',6),('3a 6b 5a 7b',8),('3a 6b 5b 5b',3),('3a 6b 5b 7a',8),('3a 6b 5b 7b',7),('3a 6b 8',4),('3a 6b 9',6),('3a 6b 7a 7a',10),('3a 6b 7a 7b',10),('3a 6b 7b 7b',8),('3a 6b 5a 10a',8),('3a 6b 7a 10b',10)]
import itertools
def sw(t): return t[:-1]+{'a':'b','b':'a'}[t[-1]] if t[-1] in 'ab' and t not in('8','9') else t
for k,v in K:
    t=tuple(sorted(k.split())); r=rows.get(t) or rows.get(tuple(sorted(sw(x) for x in t)))
    print(k.replace(' ',''),'AL:',v,'mio:',(r['N'],r['orbits']) if r else None,'OK' if r and r['d']==v else 'DIF')

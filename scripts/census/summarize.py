import json,glob,sys,collections
seed=sys.argv[1] if len(sys.argv)>1 else '1'
rows=[json.loads(l) for f in glob.glob(f'../data/census_part_s{seed}_*.jsonl') for l in open(f)]
print(len(rows),'procesados;',sum(r['N']>0 for r in rows),'con N>0;',sum(r['N']==0 for r in rows),'N=0;',sum(r['N']<0 for r in rows),'error')
fin=[r for r in rows if r['N']>0]
print('sin AL10:',sum(not any(t.startswith('10') for t in r['toks']) for r in fin))
print(sorted(collections.Counter(r['d'] for r in fin).items()))
for r in sorted(fin,key=lambda r:-r['d'])[:12]: print(r['name'],r['N'],r['orbits'],r['d'],r['nloops'])
print('N!=sum orb', [r['name'] for r in fin if sum(r['orbits'])!=r['N']])
print('loops<12',[ (r['name'],r['nloops']) for r in fin if r['nloops']<12])

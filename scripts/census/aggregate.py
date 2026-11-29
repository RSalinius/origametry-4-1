import json,glob,collections,re
def load(s): return {','.join(sorted(r['toks'])):r for f in glob.glob(f'../data/census_part_s{s}_*.jsonl') for l in open(f) for r in [json.loads(l)]}
a,b=load(1),load(2)
exact={}
cur=None
for l in open('../data/census_exact/summary.txt'):
    if l.startswith('=='): m=re.match(r'== (\S+) seed=(\d+)',l); cur=(','.join(sorted(m.group(1).split(','))),int(m.group(2)))
    elif l.startswith('N='): exact.setdefault(cur[0],[]).append(l.strip())
sing={}
for f in glob.glob('../data/census_sing_*.txt'):
    for l in open(f):
        p=l.split(); sing[','.join(sorted(p[1].split(',')))]=l.strip()
known={'AL6ab4a':5,'AL6ab5aa':5,'AL6ab5ab':10,'AL6ab5a7a':10,'AL6ab5a7b':12,'AL6ab9':8,'AL6ab7aa':11,'AL6ab7ab':15,'AL6ab7a10a':14,'AL4ab':3,'AL3ab9':4}
tab=[]
for k,r in a.items():
    s2=b[k]; ok=(r['N']==s2['N'] and r['orbits']==s2['orbits'])
    tab.append({'name':r['name'],'toks':r['toks'],'n_eq':sum(2 if t.rstrip('ab') in('4','8','9') else 1 for t in r['toks']),
      'has_AL10':any(t.startswith('10') for t in r['toks']),'N':r['N'],'orbits':r['orbits'],'d':r['d'],
      'finite_nonsingular':r['N']>0,'seed2_N':s2['N'],'seed2_orbits':s2['orbits'],'seeds_agree':ok,
      'nloops':r['nloops'],'exact_confirmation':exact.get(k),'singular_genuine_check':sing.get(k)})
fin=[t for t in tab if t['N']>0]
json.dump({'definitions':'ver scripts/census/census_lib.jl','n_candidates_nonseparable':len(tab),'n_finite':len(fin),
 'n_finite_noAL10':sum(not t['has_AL10'] for t in fin),'d_max':max(t['d'] for t in fin),
 'known_validation':known,'table':sorted(tab,key=lambda t:-t['d'])},open('../data/census_2fa.json','w'),indent=1)
print(len(tab),len(fin),sum(not t['has_AL10'] for t in fin),'seeds disagree:',sum(not t['seeds_agree'] for t in tab))
print('N==d for all finite:',all(t['N']==t['d'] for t in fin),' multi-orbit:',[t['name'] for t in fin if len(t['orbits'])>1])
c=collections.Counter(t['d'] for t in fin); print(sorted(c.items()))
print('d>=13:',sum(v for k,v in c.items() if k>=13),' d>=12:',sum(v for k,v in c.items() if k>=12))
for t in sorted(fin,key=lambda t:-t['d'])[:10]: print(t['name'],','.join(t['toks']),t['N'],t['orbits'],t['seed2_orbits'])
print([ (t['name'],t['N']) for t in fin if t['name'] in('AL3ab7ab','AL3a3b7ab','AL3ab7aa')])
print('sing nonzero:',[v for v in sing.values() if 'singular_genuine=0 ' not in v+' '])

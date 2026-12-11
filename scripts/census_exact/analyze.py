import json, glob, collections, sys
from flint import nmod_poly
ref = {r['name']: r for r in json.load(open('../data/census_2fa.json'))['table']}
runs = collections.defaultdict(dict)   # name -> (seed,p) -> record
for f in glob.glob('../data/ce_parts/s*_p*_*.jsonl'):
    for l in open(f):
        r = json.loads(l); runs[r['name']][(r['seed'], r['p'])] = r
def info(r):
    D = r['DA']; 
    if D.startswith('error') or D == 'posdim': return ('posdimA' if D=='posdim' else 'error', None)
    DA = int(D); DB = r['DB']
    if DB == 'posdim': return ('posdimB', None)
    DB = int(DB)
    res = dict(DA=DA, DB=DB, degA=int(r['degA']))
    p = r['p']
    if DA > 0:
        f = nmod_poly(r['mpA'], p)
        g = f.gcd(f.derivative())
        res['sqfree'] = (g.degree() == 0)
        c, fac = f.factor()
        res['facdeg'] = sorted([ff.degree() for ff, m in fac for _ in range(m)], reverse=True)
        res['cyclic'] = (f.degree() == DA)
    else:
        res['sqfree'] = True; res['facdeg'] = []; res['cyclic'] = True
    return ('ok', res)
if __name__ == '__main__':
    tot = len(runs); print('systems with data:', tot)
    cnt = collections.Counter(); bad = []
    for nm, d in runs.items():
        sts = {k: info(v) for k, v in d.items()}
        flag = [k for k, (s, _) in sts.items() if s != 'ok']
        if flag: bad.append((nm, flag, [sts[k][0] for k in flag])); continue
        counts = {k: v[1]['DA'] + v[1]['DB'] for k, v in sts.items()}
        N = ref[nm]['N']
        allsq = all(v[1]['sqfree'] and v[1]['cyclic'] and v[1]['DB'] == 0 for v in sts.values())
        cnt[(len(set(counts.values())) == 1, set(counts.values()) == {N}, allsq)] += 1
        if not (set(counts.values()) == {N} and allsq): print('DISC', nm, N, counts, [ (v[1]['sqfree'], v[1]['cyclic'], v[1]['DB']) for v in sts.values()])
    print(cnt); print('bad', bad[:10], len(bad))

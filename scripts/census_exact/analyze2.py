import json, collections
from analyze import runs, info, ref
def sums(degs):
    s = {0}
    for d in degs: s |= {x + d for x in s}
    return s
out = []; hist = collections.Counter(); notirr = []; dist = collections.Counter(); mism = []
for nm, d in sorted(runs.items()):
    sts = {k: info(v)[1] for k, v in d.items()}
    N = {v['DA'] + v['DB'] for v in sts.values()}
    assert len(N) == 1; N = N.pop()
    assert all(v['sqfree'] and v['cyclic'] and v['DB'] == 0 for v in sts.values())
    assert N == ref[nm]['N'], nm
    dist[N] += 1
    s1 = [v for (seed, p), v in sts.items() if seed == 1]
    S = None
    for v in s1:
        ss = sums(v['facdeg']); S = ss if S is None else S & ss
    irr = (N == 0) or (S == {0, N})
    out.append(dict(name=nm, toks=ref[nm]['toks'], N_exact=N, N_census=ref[nm]['N'], n_primes=len(s1),
        irreducible_certified=irr, common_subset_sums=sorted(S) if S is not None else [], facdeg_per_prime=[v['facdeg'] for v in s1],
        seeds_counts=sorted({(seed, v['DA']) for (seed, p), v in sts.items()}), squarefree_t_separating=True))
    if not irr: notirr.append((nm, N, sorted(S)))
json.dump(dict(method='Groebner.jl DegRevLex mod p (~2^62), saturation by (u1^2+v1^2)(u2^2+v2^2) and F_a!=F_b, validators added; Krylov min poly of t',
   n_systems=len(out), N_distribution=sorted(dist.items()), table=out), open('../data/census_exact_all.json', 'w'), indent=1)
print('systems', len(out), 'dist', sorted(dist.items()))
print('max exact', max(dist), 'nonzero', sum(v for k, v in dist.items() if k > 0))
print('irreducibility certified:', sum(o['irreducible_certified'] for o in out), 'not certified:', notirr)
print('primes per system min/max', min(o['n_primes'] for o in out), max(o['n_primes'] for o in out))

import json, sys
from sympy.combinatorics import Permutation, PermutationGroup
from sympy import factorint
def analyze(path):
    d = json.load(open(path)); n = d['n']
    gens = [Permutation(p) for p in d['perms']]
    G = PermutationGroup(gens)
    out = dict(n=n, ngens=len(gens))
    out['transitive'] = G.is_transitive()
    out['primitive'] = G.is_primitive()
    order = G.order(); out['order_factor'] = {int(k): v for k, v in factorint(order).items()}
    out['order'] = str(order)
    out['is_alt'] = bool(G.is_alt_sym()) and G.is_alt_sym() is not None
    try:
        out['is_alt_sym'] = bool(G.is_alt_sym())
    except Exception as e: out['is_alt_sym'] = str(e)
    if out['transitive'] and not out['primitive']:
        b = G.minimal_blocks()
        # blocks vector -> classes
        cl = {}
        for i, r in enumerate(b): cl.setdefault(r, []).append(i)
        out['n_blocks'] = len(cl); out['block_size'] = len(next(iter(cl.values())))
        out['blocks_first'] = list(cl.values())[:3]
    return out
if __name__ == '__main__':
    print(json.dumps(analyze(sys.argv[1]), default=str))

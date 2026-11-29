"""Enumera multiconjuntos de las 17 alineaciones de Alperin-Lang con 4 ecuaciones."""
import itertools, json, re
TOK = ['1','2a','2b','3a','3b','4a','4b','5a','5b','6a','6b','7a','7b','8','9','10a','10b']
NEQ = {t:(2 if t.rstrip('ab') in ('4','8','9') else 1) for t in TOK}
def swap(t): return t[:-1]+{'a':'b','b':'a'}[t[-1]] if t[-1] in 'ab' and t not in ('8','9') else t
def name(c):
    num = lambda t: int(re.match(r'\d+',t).group())
    out='AL'; 
    for n,g in itertools.groupby(sorted(c,key=lambda t:(num(t),t)),key=num):
        out+=str(n)+''.join(t[len(str(n)):] for t in g)
    return out
def only_one_fold(t):  # alineaciones de 1 ec. que solo involucran un pliegue
    return t in ('2a','3a','6a')
def gen():
    seen=set(); res=[]
    for k in range(2,5):
        for c in itertools.combinations_with_replacement(TOK,k):
            if sum(NEQ[t] for t in c)!=4: continue
            if c.count('1')>1: continue
            cs=tuple(sorted(swap(t) for t in c))
            key=min(tuple(sorted(c)),cs)
            if key in seen: continue
            seen.add(key); res.append(tuple(sorted(c)))
    return res
def separable(c):
    na=sum(t in ('2a','3a','6a') for t in c); nb=sum(t in ('2b','3b','6b') for t in c)
    return na>=2 or nb>=2
if __name__=="__main__":
    r=gen()
    sep=[c for c in r if separable(c)]
    ns=[c for c in r if not separable(c)]
    noal10=[c for c in ns if not any(t.startswith('10') for t in c)]
    print(len(r),len(sep),len(ns),len(noal10))
    json.dump([{'name':name(c),'toks':list(c),'sep':separable(c)} for c in r],open('combos.json','w'))

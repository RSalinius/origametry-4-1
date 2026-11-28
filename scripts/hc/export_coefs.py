import sys, os, json, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import sympy as sp
import al6ab5a7b_slices as S
S.check_model()
H = sp.expand(S.octic_lin())
P = sp.Poly(H, S.u)
cs = [sp.expand(P.coeff_monomial(S.u**k)) for k in range(9)]
vars_ = [S.c, S.s, S.x0, S.y0, S.al, S.be, S.ga, S.pp, S.qq]
here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, 'coefs.jl'), 'w') as f:
    f.write("# coeficientes u^0..u^8 de octic5a7bLin; args (c,s,x0,y0,al,be,ga,p,q)\n")
    f.write("function coefs(c,s,x0,y0,al,be,ga,p,q)\n    return [\n")
    for k, ck in enumerate(cs):
        f.write("        " + str(ck).replace('**', '^') + ("," if k < 8 else "") + "\n")
    f.write("    ]\nend\n")
random.seed(3)
tests = []
for _ in range(2):
    pt = [random.uniform(-1.5, 1.5) for _ in vars_]
    vals = [float(ck.subs(dict(zip(vars_, pt)))) for ck in cs]
    tests.append(dict(pt=pt, vals=vals))
json.dump(tests, open(os.path.join(here, 'coefs_tests.json'), 'w'))
print([len(sp.Poly(ck, *vars_).terms()) for ck in cs])

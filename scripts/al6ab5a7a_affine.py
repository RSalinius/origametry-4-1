"""AL6ab5a7a corte s=0, beta=0, objetivo P(lam u + mu), P monico generico.
Subcomandos: phase1 | export
"""
import sympy as sp, sys, os, json, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import al6ab5a7a_dedekind as A
c, s, x0, y0, al, be, ga, pp, qq, u = A.c, A.s, A.x0, A.y0, A.al, A.be, A.ga, A.pp, A.qq, A.u
lam, mu = sp.symbols('lam mu')
av = sp.symbols('a0:8')
unk = [c, x0, y0, al, ga, pp, qq, lam, mu]
NL = chr(10)
HERE = os.path.dirname(os.path.abspath(__file__))

def H_cut():
    H = sp.expand(A.octic5a7aLin(c, 0, x0, y0, al, 0, ga, pp, qq, u))
    return [sp.expand(sp.Poly(H, u).coeff_monomial(u**k)) for k in range(9)]

def eqs():
    Hc = H_cut()
    Pm = sum(av[j]*(lam*u + mu)**j for j in range(8)) + (lam*u + mu)**8
    Pc = sp.Poly(sp.expand(Pm), u)
    return [sp.expand(Hc[k] - Pc.coeff_monomial(u**k)) for k in range(9)]

def phase1():
    out = {}
    M = A.build_M()
    M0 = M.subs(s, 0)
    cs_, ys_ = sp.symbols('cs ys')
    # nucleo simbolico de M(s=0): columnas (al,be,ga,p,q)
    ns = M0.nullspace()
    print("rank M(s=0) simbolico generico =", M0.rank(), " nullspace dim", len(ns))
    for v in ns: print("  nucleo:", [sp.factor(x) for x in v])
    out['rank_M_s0'] = int(M0.rank()); out['kernel'] = [[str(sp.factor(x)) for x in v] for v in ns]
    # rango en puntos aleatorios
    rng = random.Random(1)
    rks = []
    for _ in range(5):
        sub = {c: sp.Rational(rng.randint(1,9), rng.randint(1,9)), x0: sp.Rational(rng.randint(-9,9), rng.randint(1,9)), y0: sp.Rational(rng.randint(-9,9), rng.randint(1,9))}
        rks.append(int(M0.subs(sub).rank()))
    print("rangos en puntos racionales:", rks); out['ranks_pts'] = rks
    # M restringida a columnas sin beta: rango 4?
    Mnb = M0[:, [0, 2, 3, 4]]
    print("rank M(s=0)[sin beta] =", Mnb.rank()); out['rank_no_beta'] = int(Mnb.rank())
    # componente beta del nucleo = 1 (no nula), => beta=0 legitimo
    # solucion conocida
    E = eqs()
    cv, x0v, y0v, lv, mv, gv, pv, qv = sp.Rational(3, 5), sp.Rational(-2, 3), sp.Rational(1, 7), sp.Rational(3, 2), sp.Rational(-1, 3), sp.Rational(2, 5), sp.Rational(-3, 4), sp.Rational(5, 6)
    alv = lv**8/cv
    sol = {c: cv, x0: x0v, y0: y0v, al: alv, ga: gv, pp: pv, qq: qv, lam: lv, mu: mv}
    Hc = H_cut()
    Hs = sum(Hc[k].subs(sol)*u**k for k in range(9))
    v = sp.symbols('v')
    Pv = sp.expand(Hs.subs(u, (v - mv)/lv))
    Pp = sp.Poly(Pv, v)
    assert Pp.coeff_monomial(v**8) == 1
    aval = {av[j]: Pp.coeff_monomial(v**j) for j in range(8)}
    res = [sp.simplify(e.subs(sol).subs(aval)) for e in E]
    print("residuo exacto de las 9 ecuaciones:", res); assert all(r == 0 for r in res)
    out['known_solution'] = {str(k): str(x) for k, x in sol.items()}
    out['known_a'] = {str(k): str(x) for k, x in aval.items()}
    J = sp.Matrix(E).jacobian(unk).subs(sol).subs(aval)
    print("rango jacobiano 9x9 en la solucion:", J.rank(), " det !=0:", J.det() != 0)
    out['jac_rank'] = int(J.rank())
    out['residuals_zero'] = True
    json.dump(out, open(os.path.join(HERE, 'data', 'al6ab5a7a_affine_phase1.json'), 'w'), indent=1)

def export():
    E = eqs()
    sol = json.load(open(os.path.join(HERE, 'data', 'al6ab5a7a_affine_phase1.json')))
    with open(os.path.join(HERE, 'data', 'al6ab5a7a_affine_eqs.jl'), 'w') as f:
        f.write("# generado por al6ab5a7a_affine.py export. vars: c,x0,y0,al,ga,p,q,lam,mu ; params a0..a7\n")
        f.write("function affine_eqs(c,x0,y0,al,ga,p,q,lam,mu,a0,a1,a2,a3,a4,a5,a6,a7)\n    return [\n")
        for k, e in enumerate(E):
            f.write("        " + str(e).replace('**', '^') + ("," if k < 8 else "") + "\n")
        f.write("    ]\nend\n")
    rng = random.Random(11); tests = []
    names = [str(x) for x in unk] + [str(a) for a in av]
    for _ in range(2):
        pt = [rng.uniform(-1.5, 1.5) for _ in names]
        sub = dict(zip(unk + list(av), pt))
        tests.append(dict(pt=pt, vals=[float(e.subs(sub)) for e in E]))
    json.dump(tests, open(os.path.join(HERE, 'data', 'al6ab5a7a_affine_tests.json'), 'w'))
    with open(os.path.join(HERE, 'data', 'al6ab5a7a_affine_tests.txt'), 'w') as f:
        for t_ in tests:
            f.write(' '.join(repr(x) for x in t_['pt']) + NL + ' '.join(repr(x) for x in t_['vals']) + NL)
    ks = sol['known_solution']; ka = sol['known_a']
    with open(os.path.join(HERE, 'data', 'al6ab5a7a_affine_known.txt'), 'w') as f:
        f.write(' '.join(repr(float(sp.Rational(ks[n]))) for n in ['c','x0','y0','al','ga','p','q','lam','mu']) + NL)
        f.write(' '.join(repr(float(sp.Rational(ka['a%d' % i]))) for i in range(8)) + NL)
    print("exportado", [len(sp.Poly(e, *unk, *av).terms()) for e in E])

if __name__ == '__main__':
    {'phase1': phase1, 'export': export}[sys.argv[1]]()

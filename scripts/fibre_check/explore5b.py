import sys, os, time, json, pickle
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import al6ab5a7b_dedekind as B
import sympy as sp
from flint import fmpz_mpoly_ctx
params = B.base_random(1)
data, info = B.prepare(params)
ctx = fmpz_mpoly_ctx.get(("c","X","eta"),"lex")
g=[ctx.from_dict(d) for d in data["g"]]
R01=g[0].resultant(g[1],"X")
for f,m in R01.factor()[1]:
    if list(f.degrees())==[3,0,8]:
        phi=f
c,X,eta=sp.symbols("c X eta")
d=phi.to_dict()
phis=sum(int(v)*c**m[0]*eta**m[2] for m,v in d.items())
print("phi =", phis)
print(sp.factor(phis))
# kernel structure: M, r
cc, XX, D, b, A = B.build()
sub = {D: params[4]*eta**4}
M = sp.Matrix([A[k] for k in (7,6,5,4)]).subs(sub)
M = M.subs({cc:c, XX:X})
b_ = {k: b[k].subs(sub).subs({cc:c,XX:X}) for k in b}
a4=params[0]; lam=eta**3
r = sp.Matrix([-b_[7], -b_[6], -b_[5], a4*lam**2 - b_[4]])
adj = M.adjugate()
w = (adj*r).applyfunc(sp.expand)
det = sp.factor(M.det())
print("det", det)
# gcd of w comps with det?  resultant approach: eliminate X between det's L-factor and w_i
Lf = [f for f,m in sp.factor_list(M.det())[1] if f.has(X) and f.has(eta)][0]
print("L =", Lf)
Xsol = sp.solve(Lf, X)[0]
print("X on L=0:", Xsol)
for i in range(4):
    wi = sp.together(w[i].subs(X, Xsol))
    n,dn = sp.fraction(wi)
    n = sp.factor(n)
    print("w[%d] on L=0 numerator factor degrees:"%i, [(sp.Poly(f,c,eta).degree_list(), m) for f,m in sp.factor_list(n)[1]])
    if i==0:
        for f,m in sp.factor_list(n)[1]:
            print("   ", sp.Poly(f,c,eta).degree_list(), sp.expand(f-phis)==0 or sp.expand(f+phis)==0 or sp.cancel(f/phis).is_number)

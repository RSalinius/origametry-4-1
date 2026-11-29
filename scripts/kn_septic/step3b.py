from sympy import *
import pickle
e=symbols('e'); a1,a2,a3,a4,a5=symbols('a1:6')
fl=pickle.load(open('scripts/kn_septic/res.pkl','rb'))
p=[fac for fac,m in fl[1] if degree(fac,e)==8][0]
P=Poly(p,e)
print("degree",P.degree(),"monomials in e:",[m[0] for m in P.monoms()])
print("lead coeff",factor(P.LC()))
P=Poly(expand(p/P.LC()),e)
print("variables:",P.free_symbols)
for m,co in zip(P.monoms(),P.coeffs()):
    print("e^%d: nterms %d"%(m[0],len(Add.make_args(expand(numer(together(co)))))), "den",factor(denom(together(co))))
p0=factor(P.coeff_monomial(1)); print("p_e(0) =",p0)
print("e^6 coeff:",expand(numer(together(P.coeff_monomial(e**6)))))
pickle.dump(P.as_expr(),open('scripts/kn_septic/pe.pkl','wb'))

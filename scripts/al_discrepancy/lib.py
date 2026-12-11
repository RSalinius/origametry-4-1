"""Ideal de Alperin-Lang en 4 variables (X,Y)=Fa, (Z,W)=Fb; sin saturar.
Parametrizaciones de una recta a x + b y + c = 0:
  uv   : (u, v, 1)          [u x + v y + 1 = 0]
  slope: (m, -1, k)         [y = m x + k]
  ang  : (1-t^2, 2t, d)     [normal racionalizada, a^2+b^2=(1+t^2)^2]
Alineamientos (puntos P, rectas L genericas con datos enteros):
  3a: Fa pasa por P ; 5x: Fx(P) en Fy(la otra) ; 6x: Fx(P) en L ; 7a: Fa(P) en Fb(L) ; 7b: Fb(P) en Fa(L)
  etc.  Reflexion en forma homogenea (cada punto (X,Y,W)).
"""
import sympy as sp, random, re, flint
X,Y,Z,W = sp.symbols("X Y Z W")

def line(param, A, B):
    if param=="uv": return (A,B,sp.Integer(1))
    if param=="slope": return (A,sp.Integer(-1),B)
    if param=="ang": return (1-A**2, 2*A, B)
    if param=="xslope": return (sp.Integer(-1),A,B)
    if isinstance(param, tuple):   # carta generica T*(1,A,B)
        T=param; return tuple(sp.expand(T[i][0]+T[i][1]*A+T[i][2]*B) for i in range(3))
    raise KeyError(param)

def refl(pt, F):
    """pt homogeneo (x,y,w); F=(a,b,c). Devuelve homogeneo reflejado (sin simplificar N)."""
    x,y,w = pt; a,b,c = F
    N = a**2+b**2
    s = a*x+b*y+c*w
    return (sp.expand(x*N-2*a*s), sp.expand(y*N-2*b*s), sp.expand(w*N))

def Mt(F, L):
    """imagen (homogenea) de la recta L por la reflexion en F: M^T L"""
    a,b,c = F; N=a**2+b**2; l1,l2,l3 = L
    return (sp.expand((N-2*a*a)*l1-2*a*b*l2), sp.expand(-2*a*b*l1+(N-2*b*b)*l2),
            sp.expand(-2*a*c*l1-2*b*c*l2+N*l3))

def inc(pt, L):
    return sp.expand(L[0]*pt[0]+L[1]*pt[1]+L[2]*pt[2])

def build(name, param, rng, k=9, pidx=None, lidx=None):
    r = lambda: rng.choice([i for i in range(-k,k+1) if i])
    pp=[]; ll=[]
    npp=[0]; nll=[0]
    def P():
        i = npp[0]; npp[0]+=1
        j = i if pidx is None else pidx[i]
        while len(pp)<=j: pp.append((r(), r(), 1))
        return pp[j]
    def Ln():
        i = nll[0]; nll[0]+=1
        j = i if lidx is None else lidx[i]
        while len(ll)<=j: ll.append((r(), r(), r()))
        return ll[j]
    Fa = line(param, X, Y); Fb = line(param, Z, W)
    toks = re.findall(r"\d+[ab]*", name[2:])
    # tokens: '3a','6b','5b','7a','7aa','5aa', etc.  Expandimos sufijos
    ops = []
    for t in toks:
        num = re.match(r"\d+", t).group(); suf = t[len(num):]
        if suf == "": ops.append((num,""))
        else:
            for ch in suf: ops.append((num,ch))
    eqs=[]
    F = {"a":Fa,"b":Fb}; G = {"a":Fb,"b":Fa}
    for num,s in ops:
        if num=="3": eqs.append(inc(P(), F[s]))
        elif num=="5": eqs.append(inc(refl(P(),F[s]), G[s]))
        elif num=="6": eqs.append(inc(refl(P(),F[s]), Ln()))
        elif num=="7":
            # Fs(P) in G(L)  <=>  G(Fs(P)) in L
            eqs.append(inc(refl(refl(P(),F[s]),G[s]), Ln()))
        elif num=="4":
            # Fs(L) = G : l' = M_s^T L proporcional a G=(g1,g2,g3)
            l = Mt(F[s], Ln()); g = G[s]
            eqs.append(sp.expand(l[0]*g[2]-l[2]*g[0])); eqs.append(sp.expand(l[1]*g[2]-l[2]*g[1]))
        elif num=="8":
            p1 = refl(P(),Fa); p2 = refl(P(),Fb)
            eqs.append(sp.expand(p1[0]*p2[2]-p2[0]*p1[2])); eqs.append(sp.expand(p1[1]*p2[2]-p2[1]*p1[2]))
        elif num=="9":
            l1 = Mt(Fa, Ln()); l2 = Mt(Fb, Ln())
            eqs.append(sp.expand(l1[0]*l2[2]-l2[0]*l1[2])); eqs.append(sp.expand(l1[1]*l2[2]-l2[1]*l1[2]))
        else: raise NotImplementedError(num)
    return eqs

def to_ctx(eqs, p):
    gens=[X,Y,Z,W]
    ctx = flint.nmod_mpoly_ctx.get(("X","Y","Z","W"), "lex", p) if False else None
    return None

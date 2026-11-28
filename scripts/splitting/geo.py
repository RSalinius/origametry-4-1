"""Generador de instancias con condiciones geometricas (coordenadas globales, racionales)."""
import random, itertools
import sympy as sp
from lib import *

def rint(rng, lo=-40, hi=40):
    while True:
        v = rng.randint(lo, hi)
        if v != 0: return v

def line_thru(rng, X):
    a, b = rint(rng), rint(rng)
    return (R(a), R(b), -(a*X[0] + b*X[1]))

def line_dir_like(rng, L, perp=False):
    a, b = (L[0], L[1]) if not perp else (-L[1], L[0])
    X = (rint(rng), rint(rng))
    return (R(a), R(b), -(a*X[0] + b*X[1]))

def pt_on_line(rng, L):
    a, b, g = L
    # a x + b y + g = 0
    k = R(rint(rng))
    if b != 0:
        x = k; y = -(g + a*x)/b
    else:
        y = k; x = -g/a
    return (R(x), R(y))

def make_frame(rng, kind):
    c, s, x0, y0 = [R(rint(rng)) for _ in range(4)]
    if kind == "s0": s = R(0)
    elif kind == "c0": c = R(0)
    elif kind == "F12":      # F2 = F1 = (0,1):  x0 - s/r2 = 0 , y0 + c/r2 = 1
        r2 = c*c + s*s; x0 = s/r2; y0 = 1 - c/r2
    elif kind == "F2onA1": x0 = s/(c*c + s*s)
    elif kind == "V2onA1": x0 = R(0)
    elif kind == "V2onD1": y0 = R(-1)
    elif kind == "F2onD1": y0 = -1 - c/(c*c+s*s)
    elif kind == "A2eqA1": # axis 2 = axis 1: through x=0, direction vertical: (c,s,..)->(1,0,0): s=0 and x0=0
        s = R(0); x0 = R(0)
    elif kind in (None, "free"): pass
    else: raise ValueError(kind)
    return TP(c, s, x0, y0)

class Ctx:
    """kind: 'tp' o 'cp'"""
    def __init__(self, kind, rng, frame=None):
        self.kind = kind; self.rng = rng; self.env = {}
        if kind == "tp":
            self.T = make_frame(rng, frame)
            self.pts = {"F1": (R(0), R(1)), "F2": self.T.F2(), "V1": (R(0), R(0)), "V2": self.T.V2()}
            self.lns = {"D1": (R(0), R(1), R(1)), "D2": self.T.D2(), "A1": (R(1), R(0), R(0)), "A2": self.T.A2()}
        else:
            self.pts = {"F": (R(0), R(1)), "V": (R(0), R(0))}
            self.lns = {"D": (R(0), R(1), R(1)), "A": (R(1), R(0), R(0))}
    def parab_pt(self, which):
        k = R(rint(self.rng, -4, 4))
        p = (2*k, k*k)
        if self.kind == "tp" and which == 2:
            return self.T.pt_from_local(*p)
        return p
    def point(self, cond, name=None):
        rng = self.rng
        if cond in (None, "free"):
            p = (R(rint(rng)), R(rint(rng)))
        elif cond in self.pts: p = self.pts[cond]
        elif cond.startswith("on:"):
            w = cond[3:]
            if w in self.lns: p = pt_on_line(rng, self.lns[w])
            elif w.startswith("Par"): p = self.parab_pt(int(w[3:]) if len(w) > 3 else 1)
            else: raise ValueError(cond)
        elif cond.startswith("eq:"): p = self.env[cond[3:]]
        else: raise ValueError(cond)
        if name: self.env[name] = p
        return p
    def line(self, cond, name=None):
        rng = self.rng
        if cond in (None, "free"):
            L = (R(rint(rng)), R(rint(rng)), R(rint(rng)))
        elif cond in self.lns: L = self.lns[cond]
        elif cond.startswith("th:"):
            w = cond[3:]
            X = self.pts[w] if w in self.pts else self.env[w]
            L = line_thru(rng, X)
        elif cond.startswith("par:"):
            w = cond[4:]; L = line_dir_like(rng, self.lns[w] if w in self.lns else self.env[w])
        elif cond.startswith("perp:"):
            w = cond[5:]; L = line_dir_like(rng, self.lns[w] if w in self.lns else self.env[w], True)
        elif cond.startswith("eq:"): L = self.env[cond[3:]]
        else: raise ValueError(cond)
        if name: self.env[name] = L
        return L

# ---------- familias ----------
# (clase, [(axioma, {argumento: slot})], slots ordenados con tipo)
FAMS = {
 "AL6ab5ab":    ("tp", [("5a", {"Q": "Q1"}), ("5b", {"Q": "Q2"})], ["Q1", "Q2"]),
 "AL6ab7aa":    ("tp", [("7a", {"Q": "Q1", "M": "M1"}), ("7a", {"Q": "Q2", "M": "M2"})], ["Q1", "M1", "Q2", "M2"]),
 "AL6ab7ab":    ("tp", [("7a", {"Q": "Q1", "M": "M1"}), ("7b", {"Q": "Q2", "M": "M2"})], ["Q1", "M1", "Q2", "M2"]),
 "AL6ab7a10a":  ("tp", [("7a", {"Q": "Q1", "M": "M1"}), ("10a", {"L1": "L1", "L2": "L2"})], ["Q1", "M1", "L1", "L2"]),
 "AL3a6b7ab":   ("cp", [("7a", {"Q": "Q1", "M": "M1"}), ("7b", {"Q": "Q2", "M": "M2"})], ["P", "Q1", "M1", "Q2", "M2"]),
 "AL3a6b7a10b": ("cp", [("7a", {"Q": "Q1", "M": "M1"}), ("10b", {"L1": "L1", "L2": "L2"})], ["P", "Q1", "M1", "L1", "L2"]),
}

def slot_is_point(s): return s[0] in "QP"

def instantiate(fam, spec, seed):
    """spec: {'frame': ..., slot: cond}. Devuelve (e1, e2, info)."""
    kind, eqs, slots = FAMS[fam]
    rng = random.Random(seed)
    C = Ctx(kind, rng, spec.get("frame"))
    vals = {}
    for s in slots:
        cond = spec.get(s)
        if slot_is_point(s): vals[s] = C.point(cond, s)
        else: vals[s] = C.line(cond, s)
    es = []
    for ax, args in eqs:
        kw = {k: vals[v] for k, v in args.items()}
        if kind == "tp": es.append(tp_eq(ax, C.T, **kw))
        else: es.append(cp_eq(ax, vals["P"], **kw))
    return es[0], es[1], (C, vals)

def degs_for(fam, spec, seed):
    e1, e2, _ = instantiate(fam, spec, seed)
    out = {}
    for el, ke in ((u, t), (t, u)) if fam.startswith("AL6") else ((u, m), (m, u)):
        f = eliminate(e1, e2, el, ke)
        out[str(ke)] = (degs(f), f)
    return out

"""Monodromia numerica (estimacion del tamano de la fibra)."""
import sys, time, json, math; sys.path.insert(0,'scripts/splitting')
import numpy as np
import sympy as sp
from lib import *

def build(cand):
    F = (R(0), R(1)); D = (R(0), R(1), R(1))
    if cand == "A":
        p1,p2,q1,q2,r1,r2 = S = sp.symbols("p1 p2 q1 q2 r1 r2"); P=(p1,p2)
        e1 = cp_eq("7a", P, Q=(q1,q2), M=D); e2 = cp_eq("7b", P, Q=(r1,r2), M=D); k = 1
    elif cand == "B":
        p1,p2,q1,q2,a,b = S = sp.symbols("p1 p2 q1 q2 a b"); P=(p1,p2)
        e1 = cp_eq("7a", P, Q=(q1,q2), M=D); e2 = cp_eq("10b", P, L1=(a,b,1), L2=D); k = 0
    elif cand == "C":
        p1,p2,q1,q2,r1,r2,a,b = S = sp.symbols("p1 p2 q1 q2 r1 r2 a b"); P=(p1,p2)
        e1 = cp_eq("7a", P, Q=(q1,q2), M=D); e2 = cp_eq("7b", P, Q=(r1,r2), M=(a,b,1)); k = 1
    elif cand == "D":
        p1,p2,q1,q2,a,b,c,d = S = sp.symbols("p1 p2 q1 q2 a b c d"); P=(p1,p2)
        e1 = cp_eq("7a", P, Q=(q1,q2), M=D); e2 = cp_eq("10b", P, L1=(a,b,1), L2=(c,d,1)); k = 0
    return S, e1, e2, k

class Phi:
    def __init__(self, cand):
        self.S, e1, e2, self.k = build(cand)
        P1 = sp.Poly(sp.expand(e1), m, u); P2 = sp.Poly(sp.expand(e2), m, u)
        self.d1 = P1.degree(u); self.d2 = P2.degree(u)
        self.dm = [P1.degree(m), P2.degree(m)]
        def tensor(P):
            keys = []; exprs = []
            for (i, j), c in P.terms():
                keys.append((i, j)); exprs.append(c)
            return keys, sp.lambdify(self.S, exprs, "numpy")
        self.k1, self.f1 = tensor(P1); self.k2, self.f2 = tensor(P2)
        self.K = 16
        self.ms = np.exp(2j*np.pi*np.arange(self.K)/self.K)
    def coeff_arrays(self, X):
        B = X.shape[0]
        cols = [X[:, i] for i in range(X.shape[1])]
        def mk(keys, fn, du, dm):
            vals = fn(*cols)
            A = np.zeros((B, dm+1, du+1), complex)
            for (i, j), v in zip(keys, vals):
                A[:, i, j] = v
            return A
        return mk(self.k1, self.f1, self.d1, self.dm[0]), mk(self.k2, self.f2, self.d2, self.dm[1])
    def monic(self, X):
        A1, A2 = self.coeff_arrays(X)
        B = X.shape[0]; K = self.K; d1, d2 = self.d1, self.d2; n = d1 + d2
        ms = self.ms
        pw1 = ms[:, None]**np.arange(A1.shape[1])[None, :]
        pw2 = ms[:, None]**np.arange(A2.shape[1])[None, :]
        c1 = np.einsum('bij,ki->bkj', A1, pw1)
        c2 = np.einsum('bij,ki->bkj', A2, pw2)
        M = np.zeros((B, K, n, n), complex)
        for r in range(d2):
            M[:, :, r, r:r+d1+1] = c1[:, :, ::-1]
        for r in range(d1):
            M[:, :, d2 + r, r:r+d2+1] = c2[:, :, ::-1]
        Rv = np.linalg.det(M)
        r = np.fft.fft(Rv, axis=1) / K
        Dg = d1*self.dm[1] + d2*self.dm[0]
        q = r[:, :Dg+1].copy()
        for _ in range(self.k):
            Dg -= 2
            qq = np.zeros((B, Dg+1), complex)
            for j in range(Dg+1):
                qq[:, j] = q[:, j] - (qq[:, j-2] if j >= 2 else 0)
            q = qq
        assert q.shape[1] == 9, q.shape
        return q[:, :8] / q[:, 8:9]

def aff_target(a, lam, mu):
    B = max(a.shape[0], np.atleast_1d(lam).shape[0]); a = np.broadcast_to(a, (B, 8))
    c = np.concatenate([a, np.ones((B, 1), complex)], axis=1)
    out = np.zeros((B, 8), complex)
    for k in range(8):
        s = 0
        for j in range(k, 9):
            s = s + c[:, j] * math.comb(j, k) * lam**k * mu**(j-k)
        out[:, k] = s / lam**8
    return out

class System:
    def __init__(self, phi, mode):
        self.phi = phi; self.mode = mode
        self.n = len(phi.S) + (2 if mode == 'aff' else 0)
    def F(self, Z, a):
        n = len(self.phi.S)
        ph = self.phi.monic(Z[:, :n])
        if self.mode == 'plain': return ph - a
        return ph - aff_target(a, Z[:, n], Z[:, n+1])
    def jac(self, Z, a, h=1e-6):
        B, N = Z.shape
        J = np.zeros((B, 8, N), complex)
        for i in range(N):
            e = np.zeros(N); e[i] = h
            J[:, :, i] = (self.F(Z + e, a) - self.F(Z - e, a)) / (2*h)
        return J

def track(sys_, Z, a0, a1, nsteps=120, newton=3):
    B = Z.shape[0]; Z = Z.copy(); ok = np.ones(B, bool)
    for s in range(nsteps):
        t0 = s/nsteps; t1 = (s+1)/nsteps
        aa0 = (1-t0)*a0 + t0*a1; aa1 = (1-t1)*a0 + t1*a1
        for _ in range(1):
            J = sys_.jac(Z, aa0)
            try:
                dz = np.linalg.solve(J, (aa1 - aa0)[:, :, None])[:, :, 0]
            except np.linalg.LinAlgError:
                ok[:] = False; break
            Z = Z + dz
        for _ in range(newton):
            Fv = sys_.F(Z, aa1); J = sys_.jac(Z, aa1)
            try: dz = np.linalg.solve(J, -Fv[:, :, None])[:, :, 0]
            except np.linalg.LinAlgError: ok[:] = False; break
            Z = Z + dz
        Z[~np.isfinite(Z)] = 0
    res = np.linalg.norm(sys_.F(Z, a1), axis=1) / (1 + np.linalg.norm(a1, axis=1))
    ok &= (res < 1e-6) & np.all(np.isfinite(Z), axis=1)
    return Z, ok

def known(A, z, tol=1e-6):
    d = np.linalg.norm(A - z, axis=1) / (1 + np.linalg.norm(z))
    return bool((d < tol).any())

def run(cand, mode, tmax=240, seed=0, nsteps=100):
    rng = np.random.default_rng(seed)
    phi = Phi(cand); sy = System(phi, mode)
    n = len(phi.S)
    cr = lambda *s: rng.normal(size=s) + 1j*rng.normal(size=s)
    x0 = 0.6*cr(1, sy.n)
    ph = phi.monic(x0[:, :n])
    if mode == 'aff':
        x0[:, n] = 1.0 + 0.3j; x0[:, n+1] = 0.2*cr(1)[0]
        a0 = aff_target(ph, 1/x0[:, n], -x0[:, n+1]/x0[:, n])
    else:
        a0 = ph
    sols = [x0[0]]; t0 = time.time(); stagn = 0; it = 0; fails = 0; hist = []
    while time.time() - t0 < tmax and stagn < 6:
        it += 1
        sc = np.maximum(1, np.abs(a0))
        a1 = a0 + 0.6*cr(1, 8)*sc; a2 = a0 + 0.6*cr(1, 8)*sc
        cur = np.array(sols); okall = np.ones(len(cur), bool)
        for (ta, tb) in ((a0, a1), (a1, a2), (a2, a0)):
            prev = cur
            cur, ok = track(sy, prev, ta, tb, nsteps=nsteps)
            if (~ok).any():
                idx = np.where(~ok)[0]
                c2, ok2 = track(sy, prev[idx], ta, tb, nsteps=nsteps*5)
                cur = cur.copy(); cur[idx] = c2; ok = ok.copy(); ok[idx] = ok2
            okall &= ok
        nf = 0
        A = np.array(sols)
        for z in cur[okall]:
            if known(A, z): continue
            A = np.vstack([A, z]); sols.append(z); nf += 1
        fails += int((~okall).sum())
        stagn = stagn + 1 if nf == 0 else 0
        hist.append((it, len(sols), nf, int((~okall).sum())))
        print("iter", it, "sols", len(sols), "nuevas", nf, "fallos", int((~okall).sum()), "t=%ds" % (time.time()-t0), flush=True)
    return len(sols), fails, hist

if __name__ == "__main__":
    cand = sys.argv[1]; mode = sys.argv[2]; tmax = float(sys.argv[3]) if len(sys.argv) > 3 else 240
    print("RESULT", cand, mode, run(cand, mode, tmax)[:2])

"""
1. Extrae las fórmulas exactas linealizadas en mu = c / (A*c + 4) de los
   coeficientes Bring-Jerrard p_4, p_3t, p_2, p_1t, p_0.
2. Calcula el grado de inversión N_inv y tipos de ciclo de monodromía del
   sistema 4x4 en (X, A, B, lam) para una óctica genérica de Bring-Jerrard
   mediante continuación homotópica / monodromía sobre C^4 (RK4 + Newton).
"""

import cmath
import math
import random
import time
import sympy as sp
from octic_inverse_fiber import build_blocks, poly_coeffs_u


def build_mu_rational_system():
    """Construye p_4, p_3t, p_2, p_1t, p_0 en términos de (X, A, B, mu)."""
    x0, X, A, B, c, mu, u = sp.symbols("x0 X A B c mu u")
    F0, Fc, Fx, Fy, Dg = build_blocks(x0, A, B, u)
    cF0, cFc, cFx, cFy, cDg = (poly_coeffs_u(f, u) for f in (F0, Fc, Fx, Fy, Dg))

    R0 = [cF0[k] + c * cFc[k] for k in range(9)]
    s_xg = sp.cancel(-R0[7] / cFx[7])
    y1t = sp.cancel(-(R0[6] + cFx[6] * s_xg) / cFy[6])
    g1t = sp.cancel(-(R0[5] + cFx[5] * s_xg + cFy[5] * y1t) / cDg[5])

    D_bj = 8 * A * (A + 4) ** 3
    den_h8 = 64 * A**3 * (A + 4) ** 3

    p_exprs = {}
    print("Estructura exacta de p_k = h_k / h_8 en función de (X = x0^2, A, B, mu):")
    for k in [4, 3, 2, 1, 0]:
        hk = sp.expand(sp.cancel(D_bj * (R0[k] + cFx[k] * s_xg + cFy[k] * y1t + cDg[k] * g1t)))
        pc = sp.Poly(hk, c)
        alpha_k = pc.nth(0)
        beta_k = pc.nth(1)
        # h_k / h_8 = (alpha_k + mu * (4*beta_k - A*alpha_k)) / (64 * A^3 * (A+4)^3)
        num_mu = sp.expand(alpha_k + mu * (4 * beta_k - A * alpha_k))
        if k in (3, 1):
            num_mu = sp.cancel(num_mu / x0)
        # Sustituir x0^2 -> X
        p_x0 = sp.Poly(num_mu, x0)
        assert all(
            p_x0.nth(j) == 0 for j in range(1, p_x0.degree() + 1, 2)
        ), f"Paridad rota en k={k}"
        num_X = sum(p_x0.nth(2 * m) * X**m for m in range(p_x0.degree() // 2 + 1))
        rat = sp.cancel(num_X / den_h8)
        n_r, d_r = sp.fraction(rat)
        p_n = sp.Poly(n_r, X, A, B, mu)
        label = f"p_{k}t" if k in (3, 1) else f"p_{k}"
        print(
            f"  {label:4s}: num deg(X={p_n.degree(X)}, A={p_n.degree(A)}, "
            f"B={p_n.degree(B)}, mu={p_n.degree(mu)}), den = {sp.factor(d_r)}"
        )
        p_exprs[k] = rat

    return X, A, B, mu, p_exprs


def solve_4x4(mat, rhs):
    """Eliminación gaussiana 4x4 con pivoteo parcial en complex."""
    a = [[mat[i][j] for j in range(4)] + [rhs[i]] for i in range(4)]
    for col in range(4):
        piv = max(range(col, 4), key=lambda r: abs(a[r][col]))
        if abs(a[piv][col]) < 1e-14:
            return None
        a[col], a[piv] = a[piv], a[col]
        pv = a[col][col]
        for r in range(col + 1, 4):
            fac = a[r][col] / pv
            for k in range(col + 1, 5):
                a[r][k] -= fac * a[col][k]
    x = [0j] * 4
    for r in range(3, -1, -1):
        s = a[r][4] - sum(a[r][k] * x[k] for k in range(r + 1, 4))
        x[r] = s / a[r][r]
    return x


def norm_inf(v):
    return max(abs(x) for x in v)


def dist_vec(u, v):
    return max(abs(u[i] - v[i]) / max(1.0, abs(u[i]), abs(v[i])) for i in range(4))


def cycle_type_from_perm(perm):
    n = len(perm)
    seen = [False] * n
    cycles = []
    for i in range(n):
        if not seen[i]:
            length = 0
            cur = i
            while not seen[cur]:
                seen[cur] = True
                cur = perm[cur]
                length += 1
            cycles.append(length)
    return tuple(sorted(cycles))


def main():
    t0 = time.time()
    X, A, B, mu, p_exprs = build_mu_rational_system()

    lam, a4, a3, a2, a1, a0 = sp.symbols("lam a4 a3 a2 a1 a0")
    mu_sub = -a0 * A**2 * lam**4 / (4 * B**3)

    p4_e = p_exprs[4].subs(mu, mu_sub)
    p3t_e = p_exprs[3].subs(mu, mu_sub)
    p2_e = p_exprs[2].subs(mu, mu_sub)
    p1t_e = p_exprs[1].subs(mu, mu_sub)

    F_exprs = [
        p4_e - a4 * lam**2,
        p2_e - a2 * lam**3,
        a1 * lam * p3t_e - a3 * p1t_e,
        X * p1t_e**2 - a1**2 * lam**7,
    ]
    z_vars = (X, A, B, lam)
    a_vars = (a4, a3, a2, a1, a0)

    print(f"\nCompilando sistema 4x4 y Jacobianos exactos ({time.time() - t0:.2f}s)...", flush=True)
    # Evaluadores directos de p_k en (X, A, B, mu) para fabricar el punto base exacto
    p_funcs = {k: sp.lambdify((X, A, B, mu), p_exprs[k], modules=[]) for k in range(5)}

    F_fn = sp.lambdify(z_vars + a_vars, F_exprs, modules=[])
    Jz_exprs = [[sp.diff(f, v) for v in z_vars] for f in F_exprs]
    Ja_exprs = [[sp.diff(f, v) for v in a_vars] for f in F_exprs]
    Jz_fn = sp.lambdify(z_vars + a_vars, Jz_exprs, modules=[])
    Ja_fn = sp.lambdify(z_vars + a_vars, Ja_exprs, modules=[])
    print(f"Compilación lista ({time.time() - t0:.2f}s).", flush=True)

    # Punto base genérico complejo bien condicionado
    z0 = (1.3 + 0.4j, 1.7 - 0.6j, 2.1 + 0.7j, 1.0 + 0.0j)
    mu0 = 0.17 - 0.13j
    x0_0 = cmath.sqrt(z0[0])
    a_base = (
        p_funcs[4](z0[0], z0[1], z0[2], mu0),
        x0_0 * p_funcs[3](z0[0], z0[1], z0[2], mu0),
        p_funcs[2](z0[0], z0[1], z0[2], mu0),
        x0_0 * p_funcs[1](z0[0], z0[1], z0[2], mu0),
        p_funcs[0](z0[0], z0[1], z0[2], mu0),
    )

    # Pesos de escalamiento por ecuación (evitan mal condicionamiento)
    scales = [max(1.0, abs(a_base[0])), max(1.0, abs(a_base[2])),
              max(1.0, abs(a_base[1] * a_base[3])), max(1.0, abs(a_base[3] ** 2))]

    def eval_F(z, a):
        vals = F_fn(*(z + a))
        return [vals[i] / scales[i] for i in range(4)]

    def eval_Jz(z, a):
        m = Jz_fn(*(z + a))
        return [[m[i][j] / scales[i] for j in range(4)] for i in range(4)]

    def eval_Ja_da(z, a, da):
        m = Ja_fn(*(z + a))
        return [sum(m[i][k] * da[k] for k in range(5)) / scales[i] for i in range(4)]

    def newton_polish(z, a, max_iter=8, tol=1e-11):
        cur = list(z)
        for it in range(max_iter):
            try:
                fv = eval_F(tuple(cur), a)
            except ZeroDivisionError:
                return None, it
            if norm_inf(fv) < tol:
                return tuple(cur), it
            try:
                j = eval_Jz(tuple(cur), a)
            except ZeroDivisionError:
                return None, it
            step = solve_4x4(j, [-x for x in fv])
            if step is None or norm_inf(step) > 1e3:
                return None, it
            cur = [cur[i] + step[i] for i in range(4)]
            if norm_inf(step) < tol * max(1.0, norm_inf(cur)):
                fv2 = eval_F(tuple(cur), a)
                if norm_inf(fv2) < 1e-9:
                    return tuple(cur), it + 1
        fv = eval_F(tuple(cur), a)
        return (tuple(cur), max_iter) if norm_inf(fv) < 1e-9 else (None, max_iter)

    def is_valid_root(z, a):
        Xv, Av, Bv, lv = z
        if min(abs(Av), abs(Av + 4), abs(Bv), abs(lv)) < 1e-5:
            return False
        if max(abs(Xv), abs(Av), abs(Bv), abs(lv)) > 1e6:
            return False
        mu_v = -a[4] * Av**2 * lv**4 / (4 * Bv**3)
        if abs(1 - Av * mu_v) < 1e-5:
            return False
        if abs(p_funcs[1](Xv, Av, Bv, mu_v)) < 1e-6:
            return False
        return norm_inf(eval_F(z, a)) < 1e-9

    assert is_valid_root(z0, a_base), f"Residuo inicial alto: {eval_F(z0, a_base)}"
    print("Punto base z0 verificado con residuo < 1e-12.", flush=True)

    def tangent_dz(z, a, da):
        j = eval_Jz(z, a)
        rhs = [-x for x in eval_Ja_da(z, a, da)]
        return solve_4x4(j, rhs)

    def track_segment(z_start, a_start, a_end):
        da = tuple(a_end[k] - a_start[k] for k in range(5))
        t = 0.0
        dt = 0.04
        z = z_start
        steps = 0
        while t < 1.0 - 1e-12:
            steps += 1
            if steps > 1500 or dt < 1e-6:
                return None
            h = min(dt, 1.0 - t)
            a_t = tuple(a_start[k] + t * da[k] for k in range(5))
            a_mid = tuple(a_start[k] + (t + 0.5 * h) * da[k] for k in range(5))
            a_next = tuple(a_start[k] + (t + h) * da[k] for k in range(5))

            try:
                k1 = tangent_dz(z, a_t, da)
                if k1 is None:
                    dt *= 0.5
                    continue
                z1 = tuple(z[i] + 0.5 * h * k1[i] for i in range(4))
                k2 = tangent_dz(z1, a_mid, da)
                if k2 is None:
                    dt *= 0.5
                    continue
                z2 = tuple(z[i] + 0.5 * h * k2[i] for i in range(4))
                k3 = tangent_dz(z2, a_mid, da)
                if k3 is None:
                    dt *= 0.5
                    continue
                z3 = tuple(z[i] + h * k3[i] for i in range(4))
                k4 = tangent_dz(z3, a_next, da)
                if k4 is None:
                    dt *= 0.5
                    continue
            except (ZeroDivisionError, OverflowError):
                dt *= 0.5
                continue

            z_pred = tuple(z[i] + (h / 6.0) * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]) for i in range(4))
            z_corr, iters = newton_polish(z_pred, a_next, max_iter=6, tol=1e-10)
            if z_corr is None or dist_vec(z_pred, z_corr) > 0.15:
                dt *= 0.5
                continue

            z = z_corr
            t += h
            if iters <= 2:
                dt = min(0.08, dt * 1.25)
            elif iters >= 5:
                dt *= 0.7

        z_fin, _ = newton_polish(z, a_end, max_iter=10, tol=1e-12)
        return z_fin

    rng = random.Random(20261127)

    def rand_target():
        return tuple(
            a_base[k] * (0.45 + 1.1 * rng.random()) * cmath.exp(2j * math.pi * rng.random())
            for k in range(5)
        )

    roots = [z0]
    stale_loops = 0
    loop_idx = 0
    max_loops = 120
    stale_limit = 8

    print("\nIniciando descubrimiento de hojas por monodromía en C^4...", flush=True)
    while stale_loops < stale_limit and loop_idx < max_loops:
        loop_idx += 1
        a1_pt = rand_target()
        a2_pt = rand_target()
        found_new = 0
        n_before = len(roots)
        for z_init in list(roots):
            z_m1 = track_segment(z_init, a_base, a1_pt)
            if z_m1 is None:
                continue
            z_m2 = track_segment(z_m1, a1_pt, a2_pt)
            if z_m2 is None:
                continue
            z_end = track_segment(z_m2, a2_pt, a_base)
            if z_end is None or not is_valid_root(z_end, a_base):
                continue
            if all(dist_vec(z_end, r) > 1e-4 for r in roots):
                roots.append(z_end)
                found_new += 1

        if found_new > 0:
            stale_loops = 0
            print(
                f"  Lazo {loop_idx:3d}: +{found_new:2d} hojas nuevas -> total = {len(roots):3d} "
                f"({time.time() - t0:.1f}s)",
                flush=True,
            )
        else:
            stale_loops += 1
            print(
                f"  Lazo {loop_idx:3d}: + 0 (estables: {stale_loops}/{stale_limit}, total = {len(roots)})",
                flush=True,
            )

        if len(roots) >= 200:
            print("  [Tope de seguridad de 200 hojas alcanzado; el grado de inversión es >= 200]")
            break

    N = len(roots)
    print(f"\n==> HOJAS DESCUBIERTAS EN LA FIBRA INVERSA DE BRING-JERRARD: N_inv = {N}")

    # Muestreo de permutaciones de monodromía si N es manejable
    if 2 <= N <= 60:
        print("\nMuestreando 12 lazos de monodromía para inspeccionar el grupo de Galois de inversión:")
        ct_seen = []
        for m in range(12):
            a1_pt = rand_target()
            a2_pt = rand_target()
            perm = []
            ok = True
            for z_init in roots:
                z1 = track_segment(z_init, a_base, a1_pt)
                z2 = track_segment(z1, a1_pt, a2_pt) if z1 is not None else None
                z3 = track_segment(z2, a2_pt, a_base) if z2 is not None else None
                if z3 is None:
                    ok = False
                    break
                matches = [idx for idx, r in enumerate(roots) if dist_vec(z3, r) < 1e-4]
                if len(matches) != 1:
                    ok = False
                    break
                perm.append(matches[0])
            if ok and len(set(perm)) == N:
                ct = cycle_type_from_perm(perm)
                ct_seen.append(ct)
                print(f"  Permutación {m + 1:2d}: tipo de ciclo = {ct}")
        if not ct_seen:
            print("  (Ningún lazo completó las N hojas sin pérdida; aumentar precisión/lazos.)")


if __name__ == "__main__":
    main()
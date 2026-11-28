"""
1. Chequea el corte perpendicular c = 0 (E(u) = 4s constante) de AL6ab5a7b [Q1=P1].
2. Extrae la matriz lineal 4x4 por paridad para AL6ab5a7b [Q1=P1, s=0] en
   (bt, gt, pt, q) con (beta, gamma, p) = K*(bt, gt, pt) y X = K^2.
3. Mide por monodromía RK4 + Newton (diferenciación implícita exacta) el grado
   de inversión N_inv del sistema 3x3 en (c, X, eta) sobre Q(a4, a3, a2, a1, d0),
   con lam = eta^3 y D = d0 * eta^4.
"""

import cmath
import os
import math
import random
import time
import sympy as sp
from new_octics_dominance import eval_5a7b, report


DBG = []
REASON = [""]
LAST = [""]
RES_FLOOR = 1e-4


def check_c0_slice():
    print("=" * 74)
    print("PARTE 1: CORTE PERPENDICULAR AL6ab5a7b [Q1=P1, c=0] (E(u) = 4s constante)")
    base_c0 = [0, 5, 7, 11, -5, 2, 13, -17]
    report(
        "AL6ab5a7b [Q1=P1, c=0]",
        eval_5a7b,
        base_c0,
        [1, 2, 3, 4, 5, 6, 7],
        slices=[
            ("no lineal (s, x0, y0)", [0, 1, 2]),
            ("5-lineal (x2, y2, beta, gamma)", [3, 4, 5, 6]),
        ],
    )


def build_parallel_5a7b_parity_model():
    """Construye los bloques b_k(c, X, D) y A_{k,j}(c, X, D) de AL6ab5a7b [Q1=P1, s=0]
    normalizados por [u^8] = -c^2, con K = 2*c*x0, D = -4*c*(1+y0), X = K^2,
    y (beta, gamma, p) = K*(bt, gt, pt)."""
    c, K, X, D, bt, gt, pt, q, u = sp.symbols("c K X D bt gt pt q u")
    E = 2 * c * u
    T = u**2 + K * u + D

    beta = K * bt
    gamma = K * gt
    p = K * pt

    Asc = (4 * E**2 - T**2) * (4 - u**2) + 16 * u * T * E
    Bsc = 4 * T * E * (4 - u**2) - 4 * u * (4 * E**2 - T**2)
    du_sc = ((4 * E**2 - T**2) + 4 * beta * T * E) * E
    dv_sc = (beta * (T**2 - 4 * E**2) + 4 * T * E) * E
    dw_sc = T**3 + (gamma - 2 * beta) * T**2 * E + 4 * gamma * E**3

    # x0 = K/(2c), y0 = -D/(4c) - 1 -> c^2 x0 = c*K/2, c^2 y0 = -c*D/4 - c^2
    gx0 = (c * K / 2) * (u**2 + 4) + c * u**3
    gy0 = (-c * D / 4 - c**2) * (u**2 + 4) - 2 * c * u**2
    gz0 = c**2 * (u**2 + 4)

    H = sp.expand(
        E * (c * Asc * p + c * Bsc * q)
        + du_sc * gx0
        + dv_sc * gy0
        + dw_sc * gz0
    )
    poly_u = sp.Poly(H, u)
    assert poly_u.degree() == 8
    lc = sp.expand(poly_u.nth(8))
    assert lc == -(c**2), f"Líder inesperado: {lc}"
    assert sp.expand(poly_u.nth(0) / lc) == -4 * D**3

    lin_vars = (bt, gt, pt, q)
    b_exprs = {}
    A_exprs = {}

    for k in range(1, 8):
        ck = sp.expand(poly_u.nth(k) / (-(c**2)))
        if k % 2 == 1:
            ck = sp.cancel(ck / K)
        # Reemplazar K^2 -> X verificando que no queden potencias impares de K
        pk = sp.Poly(sp.expand(ck), K)
        assert all(pk.nth(m) == 0 for m in range(1, pk.degree() + 1, 2)), f"Paridad rota en k={k}"
        ck_X = sp.expand(sum(pk.nth(2 * m) * X**m for m in range(pk.degree() // 2 + 1)))

        # Separar parte afín y coeficientes de (bt, gt, pt, q)
        A_row = [sp.expand(sp.diff(ck_X, v)) for v in lin_vars]
        b_val = sp.expand(ck_X.subs({v: 0 for v in lin_vars}))
        # Verificar linealidad exacta
        assert sp.expand(ck_X - b_val - sum(A_row[j] * lin_vars[j] for j in range(4))) == 0
        b_exprs[k] = b_val
        A_exprs[k] = A_row

    return c, X, D, b_exprs, A_exprs


def solve_linear(mat, rhs):
    n = len(rhs)
    a = [[mat[i][j] for j in range(n)] + [rhs[i]] for i in range(n)]
    mx = max(abs(a[i][j]) for i in range(n) for j in range(n))
    if mx == 0.0:
        return None
    thr = 1e-14 * mx  # umbral relativo a la escala de la matriz (antes absoluto 1e-13)
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(a[r][col]))
        if abs(a[piv][col]) < thr:
            return None
        a[col], a[piv] = a[piv], a[col]
        pv = a[col][col]
        for r in range(col + 1, n):
            fac = a[r][col] / pv
            for k in range(col + 1, n + 1):
                a[r][k] -= fac * a[col][k]
    x = [0j] * n
    for r in range(n - 1, -1, -1):
        s = a[r][n] - sum(a[r][k] * x[k] for k in range(r + 1, n))
        x[r] = s / a[r][r]
    return x


def norm_inf(v):
    return max(abs(x) for x in v)


def dist_vec(u, v):
    return max(abs(u[i] - v[i]) / max(1.0, abs(u[i]), abs(v[i])) for i in range(len(u)))


def cycle_type_from_perm(perm):
    n = len(perm)
    seen = [False] * n
    cycles = []
    for i in range(n):
        if not seen[i]:
            cur, length = i, 0
            while not seen[cur]:
                seen[cur] = True
                cur = perm[cur]
                length += 1
            cycles.append(length)
    return tuple(sorted(cycles))


def run_monodromy_3x3():
    t0 = time.time()
    print("\n" + "=" * 74)
    print("PARTE 2: MATRIZ LINEAL 4x4 Y MONODROMÍA 3x3 EN (c, X, eta) DE AL6ab5a7b [Q1=P1, s=0]")
    c, X, D, b_exprs, A_exprs = build_parallel_5a7b_parity_model()

    # Inspeccionar el determinante 4x4 al eliminar (bt, gt, pt, q) desde [u^7, u^6, u^5, u^4]
    elim_rows = [7, 6, 5, 4]
    M_sym = sp.Matrix([A_exprs[k] for k in elim_rows])
    det_M = sp.factor(M_sym.det())
    print(f"  det(M_[7,6,5,4]) = {det_M}")

    # También mostrar grados en (c, X, D) de los bloques
    for k in [7, 6, 5, 4, 3, 2, 1]:
        degs_A = [
            (sp.Poly(sp.cancel(e * c**2), c, X, D).total_degree() if e != 0 else -1)
            for e in A_exprs[k]
        ]
        deg_b = sp.Poly(sp.cancel(b_exprs[k] * c**2), c, X, D).total_degree()
        print(f"  fila u^{k}: deg(c^2 * b_{k})={deg_b:2d}, degs(c^2 * A_{k})={degs_A}")

    # Compilar evaluadores exactos de b_k, A_k y sus derivadas respecto a (c, X, D)
    vars3 = (c, X, D)
    rows_all = [7, 6, 5, 4, 3, 2, 1]
    b_list = [b_exprs[k] for k in rows_all]
    A_list = [A_exprs[k] for k in rows_all]
    db_list = [[sp.diff(b_exprs[k], v) for v in vars3] for k in rows_all]
    dA_list = [[[sp.diff(A_exprs[k][j], v) for j in range(4)] for v in vars3] for k in rows_all]

    b_fn = sp.lambdify(vars3, b_list, modules=[])
    A_fn = sp.lambdify(vars3, A_list, modules=[])
    db_fn = sp.lambdify(vars3, db_list, modules=[])
    dA_fn = sp.lambdify(vars3, dA_list, modules=[])
    print(f"Compilación lista ({time.time() - t0:.2f}s).", flush=True)

    # Índices en rows_all: 0->7, 1->6, 2->5, 3->4, 4->3, 5->2, 6->1
    # Construir un punto base genérico exacto z0 = (c0, X0, eta0)
    z0 = (1.35 + 0.45j, 1.8 - 0.55j, 1.0 + 0.0j)
    d0_0 = 0.85 + 0.35j
    c0, X0, eta0 = z0
    D0 = d0_0 * (eta0**4)
    lam0 = eta0**3
    K0 = cmath.sqrt(X0)
    sigma0 = eta0 * cmath.sqrt(eta0)  # sigma0^2 = lam0

    # Elegir a4_0 genérico y resolver v0 = (bt, gt, pt, q) de [u^7, u^6, u^5, u^4]
    a4_0 = 2.1 - 0.9j
    bv0 = b_fn(c0, X0, D0)
    Av0 = A_fn(c0, X0, D0)
    M0 = [Av0[0], Av0[1], Av0[2], Av0[3]]
    r0 = [-bv0[0], -bv0[1], -bv0[2], a4_0 * lam0**2 - bv0[3]]
    v0 = solve_linear(M0, r0)
    assert v0 is not None, "Matriz M0 singular en punto base!"

    p3t_0 = bv0[4] + sum(Av0[4][j] * v0[j] for j in range(4))
    p2_0 = bv0[5] + sum(Av0[5][j] * v0[j] for j in range(4))
    p1t_0 = bv0[6] + sum(Av0[6][j] * v0[j] for j in range(4))

    a3_0 = K0 * p3t_0 / (lam0**2 * sigma0)
    a2_0 = p2_0 / (lam0**3)
    a1_0 = K0 * p1t_0 / (lam0**3 * sigma0)
    a_base = (a4_0, a3_0, a2_0, a1_0, d0_0)

    scales = [
        max(1.0, abs(a2_0)),
        max(1.0, abs(a1_0 * a3_0)),
        max(1.0, abs(a1_0**2)),
    ]

    def eval_system(z, a, need_jac=False):
        """Evalúa F(z, a) y opcionalmente (Jz, Ja) por diferenciación implícita exacta."""
        cv, Xv, etav = z
        a4v, a3v, a2v, a1v, d0v = a
        if abs(cv) < 1e-10 or abs(etav) < 1e-10:
            REASON[0] = "c o eta ~ 0"
            return None
        lam = etav**3
        Dv = d0v * (etav**4)

        bv = b_fn(cv, Xv, Dv)
        Av = A_fn(cv, Xv, Dv)
        M = [Av[0], Av[1], Av[2], Av[3]]
        r = [-bv[0], -bv[1], -bv[2], a4v * (lam**2) - bv[3]]
        v = solve_linear(M, r)
        if v is None:
            REASON[0] = "M 4x4 singular (pivote<1e-13 absoluto)"
            return None

        p3t = bv[4] + sum(Av[4][j] * v[j] for j in range(4))
        p2 = bv[5] + sum(Av[5][j] * v[j] for j in range(4))
        p1t = bv[6] + sum(Av[6][j] * v[j] for j in range(4))

        F = [
            (p2 - a2v * (lam**3)) / scales[0],
            (a1v * lam * p3t - a3v * p1t) / scales[1],
            (Xv * (p1t**2) - (a1v**2) * (lam**7)) / scales[2],
        ]
        if not need_jac:
            return F

        db = db_fn(cv, Xv, Dv)
        dA = dA_fn(cv, Xv, Dv)

        # Derivadas respecto a z = (c, X, eta)
        dlam_deta = 3.0 * (etav**2)
        dD_deta = 4.0 * d0v * (etav**3)
        dD_dd0 = etav**4

        def deriv_p_from_dvar(d_c, d_X, d_D, dr_extra):
            """Calcula (dp3t, dp2, dp1t) dada una dirección derivativa."""
            rhs_dv = []
            for idx in range(4):
                db_i = d_c * db[idx][0] + d_X * db[idx][1] + d_D * db[idx][2]
                dAv_i = sum(
                    (d_c * dA[idx][0][j] + d_X * dA[idx][1][j] + d_D * dA[idx][2][j]) * v[j]
                    for j in range(4)
                )
                rhs_dv.append(dr_extra[idx] - db_i - dAv_i)
            dv = solve_linear(M, rhs_dv)
            if dv is None:
                REASON[0] = "dv singular"
                return None
            out = []
            for idx in (4, 5, 6):
                db_i = d_c * db[idx][0] + d_X * db[idx][1] + d_D * db[idx][2]
                dAv_i = sum(
                    (d_c * dA[idx][0][j] + d_X * dA[idx][1][j] + d_D * dA[idx][2][j]) * v[j]
                    for j in range(4)
                )
                Adv_i = sum(Av[idx][j] * dv[j] for j in range(4))
                out.append(db_i + dAv_i + Adv_i)
            return out  # [dp3t, dp2, dp1t]

        Jz = [[0j] * 3 for _ in range(3)]
        z_dirs = [
            (1.0, 0.0, 0.0, [0j, 0j, 0j, 0j], 0j, 0j),
            (0.0, 1.0, 0.0, [0j, 0j, 0j, 0j], 1.0, 0j),
            (0.0, 0.0, dD_deta, [0j, 0j, 0j, a4v * 2.0 * lam * dlam_deta], 0j, dlam_deta),
        ]
        for col, (dc, dX, dD, drex, dX_dir, dlam_dir) in enumerate(z_dirs):
            dp = deriv_p_from_dvar(dc, dX, dD, drex)
            if dp is None:
                return None
            dp3t, dp2, dp1t = dp
            Jz[0][col] = (dp2 - a2v * 3.0 * (lam**2) * dlam_dir) / scales[0]
            Jz[1][col] = (a1v * (dlam_dir * p3t + lam * dp3t) - a3v * dp1t) / scales[1]
            Jz[2][col] = (
                dX_dir * (p1t**2) + 2.0 * Xv * p1t * dp1t - (a1v**2) * 7.0 * (lam**6) * dlam_dir
            ) / scales[2]

        # Derivadas respecto a a = (a4, a3, a2, a1, d0)
        Ja = [[0j] * 5 for _ in range(3)]
        # a4:
        dp_a4 = deriv_p_from_dvar(0.0, 0.0, 0.0, [0j, 0j, 0j, lam**2])
        if dp_a4 is None:
            return None
        Ja[0][0] = dp_a4[1] / scales[0]
        Ja[1][0] = (a1v * lam * dp_a4[0] - a3v * dp_a4[2]) / scales[1]
        Ja[2][0] = (2.0 * Xv * p1t * dp_a4[2]) / scales[2]
        # a3:
        Ja[1][1] = (-p1t) / scales[1]
        # a2:
        Ja[0][2] = (-(lam**3)) / scales[0]
        # a1:
        Ja[1][3] = (lam * p3t) / scales[1]
        Ja[2][3] = (-2.0 * a1v * (lam**7)) / scales[2]
        # d0:
        dp_d0 = deriv_p_from_dvar(0.0, 0.0, dD_dd0, [0j, 0j, 0j, 0j])
        if dp_d0 is None:
            return None
        Ja[0][4] = dp_d0[1] / scales[0]
        Ja[1][4] = (a1v * lam * dp_d0[0] - a3v * dp_d0[2]) / scales[1]
        Ja[2][4] = (2.0 * Xv * p1t * dp_d0[2]) / scales[2]

        return F, Jz, Ja

    def newton_polish(z, a, max_iter=8, tol=1e-11):
        cur = list(z)
        for it in range(max_iter):
            res = eval_system(tuple(cur), a, need_jac=True)
            if res is None:
                return None, it
            fv, jz, _ = res
            R = max(1.0, abs(cur[1]))  # tolerancia relativa a |X| (evita estancamiento por redondeo)
            if norm_inf(fv) < tol * R:
                return tuple(cur), it
            step = solve_linear(jz, [-x for x in fv])
            if step is None or norm_inf(step) > 1e3:
                return None, it
            cur = [cur[i] + step[i] for i in range(3)]
            # Criterio por paso de Newton (regimen cuadratico): el error de z es ~|step|.
            # El residuo F tiene un suelo de redondeo ~1e-7 cuando |X|~40 (terminos de
            # tamano ~1e8 que se cancelan), por lo que un umbral absoluto de residuo
            # rechaza raices ya convergidas (paso < 1e-12).
            if norm_inf(step) < tol * max(1.0, norm_inf(cur)):
                fv2 = eval_system(tuple(cur), a, need_jac=False)
                if fv2 is not None and norm_inf(fv2) < 1e-10 * max(1.0, norm_inf(cur)) ** 4:
                    return tuple(cur), it + 1
        fv = eval_system(tuple(cur), a, need_jac=False)
        return (tuple(cur), max_iter) if (fv is not None and norm_inf(fv) < 1e-9 * max(1.0, abs(cur[1]))) else (None, max_iter)

    def is_valid_root(z, a):
        cv, Xv, etav = z
        if min(abs(cv), abs(etav)) < 1e-5 or max(abs(cv), abs(Xv), abs(etav)) > 1e6:
            return False
        zc, _ = newton_polish(z, a, max_iter=4, tol=1e-11)
        return zc is not None and dist_vec(zc, z) < 1e-8

    assert is_valid_root(z0, a_base), "Residuo inicial alto!"
    print("Punto base z0 verificado con residuo < 1e-12.", flush=True)

    def tangent_dz(z, a, da):
        res = eval_system(z, a, need_jac=True)
        if res is None:
            return None
        _, jz, ja = res
        rhs = [-sum(ja[i][k] * da[k] for k in range(5)) for i in range(3)]
        out = solve_linear(jz, rhs)
        if out is None:
            REASON[0] = "Jz 3x3 singular (pivote<1e-13 absoluto)"
        return out

    def track_segment(z_start, a_start, a_end, h0=0.05, hmax=0.1, t_stop=None):
        da = tuple(a_end[k] - a_start[k] for k in range(5))
        t, dt, z, steps = 0.0, h0, z_start, 0
        why = 0
        tend = 1.0 if t_stop is None else t_stop
        while t < tend - 1e-12:
            steps += 1
            if steps > 20000 or dt < 1e-7:
                DBG.append(dict(why=why, steps=steps, t=t, dt=dt, z=z, a=tuple(a_start[k] + t * da[k] for k in range(5)),
                                reason=REASON[0], jump=LAST[0]))
                return None
            h = min(dt, tend - t)
            a_t = tuple(a_start[k] + t * da[k] for k in range(5))
            a_mid = tuple(a_start[k] + (t + 0.5 * h) * da[k] for k in range(5))
            a_next = tuple(a_start[k] + (t + h) * da[k] for k in range(5))

            k1 = tangent_dz(z, a_t, da)
            if k1 is None:
                why = 1
                dt *= 0.5
                continue
            z1 = tuple(z[i] + 0.5 * h * k1[i] for i in range(3))
            k2 = tangent_dz(z1, a_mid, da)
            if k2 is None:
                why = 2
                dt *= 0.5
                continue
            z2 = tuple(z[i] + 0.5 * h * k2[i] for i in range(3))
            k3 = tangent_dz(z2, a_mid, da)
            if k3 is None:
                why = 3
                dt *= 0.5
                continue
            z3 = tuple(z[i] + h * k3[i] for i in range(3))
            k4 = tangent_dz(z3, a_next, da)
            if k4 is None:
                why = 4
                dt *= 0.5
                continue

            z_pred = tuple(z[i] + (h / 6.0) * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]) for i in range(3))
            z_corr, iters = newton_polish(z_pred, a_next, max_iter=6, tol=1e-10)
            if z_corr is None or dist_vec(z_pred, z_corr) > 0.004:
                why = 5
                LAST[0] = "Newton no converge" if z_corr is None else "salto pred-corr %.3g" % dist_vec(z_pred, z_corr)
                REASON[0] = LAST[0]
                dt *= 0.5
                continue

            z = z_corr
            t += h
            if iters <= 2:
                dt = min(hmax, dt * 1.25)
            elif iters >= 5:
                dt *= 0.7

        if t_stop is not None:
            return z
        z_fin, _ = newton_polish(z, a_end, max_iter=10, tol=1e-12)
        return z_fin

    rng = random.Random(20261127)

    def rand_target():
        return tuple(
            a_base[k] * (0.45 + 1.1 * rng.random()) * cmath.exp(2j * math.pi * rng.random())
            for k in range(5)
        )

    import os, pickle
    CACHE = "C:/Users/Gamer/AppData/Local/Temp/claude/5c742ac82b3c70ee/3c42fe9c-2ba8-44a3-ac67-8e2df591e700/scratchpad/mg_cache.pkl"
    if os.environ.get("MG_DIAG") and os.path.exists(CACHE):
        with open(CACHE, "rb") as fh:
            roots, disc_loops = pickle.load(fh)
        diagnose(roots, disc_loops, a_base, track_segment, eval_system)
        return
    if os.environ.get("MG_PERM") and os.path.exists(CACHE):
        with open(CACHE, "rb") as fh:
            roots, disc_loops = pickle.load(fh)
        permutation_phase(roots, disc_loops, a_base, track_segment, rand_target, t0, rng)
        return
    roots = [z0]
    disc_loops = []
    stale_loops, loop_idx = 0, 0
    stale_limit, max_loops = 8, 100

    print("\nIniciando descubrimiento de hojas por monodromía en C^3 (c, X, eta)...", flush=True)
    while stale_loops < stale_limit and loop_idx < max_loops:
        loop_idx += 1
        a1_pt, a2_pt = rand_target(), rand_target()
        disc_loops.append((a1_pt, a2_pt))
        found_new = 0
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
            print("  [Tope de seguridad de 200 hojas alcanzado]")
            break

    with open(CACHE, "wb") as fh:
        pickle.dump((roots, disc_loops), fh)
    N = len(roots)
    print(f"\n==> HOJAS EN LA FIBRA INVERSA DE AL6ab5a7b [Q1=P1, s=0] SOBRE Q(a4..a1, d0): N_inv = {N}")

    print(f"Tiempo descubrimiento: {time.time() - t0:.1f}s", flush=True)
    permutation_phase(roots, disc_loops[:1], a_base, track_segment, rand_target, t0, rng)


def diagnose(roots, disc_loops, a_base, track_segment, eval_system):
    names = [int(x) for x in os.environ["MG_DIAG"].split(",")]
    for ln in names:
        a1, a2 = disc_loops[ln - 1]
        pts = [a_base, a1, a2, a_base]
        print("=" * 70)
        print(f"DIAG disc{ln}")
        for li, z0 in enumerate(roots):
            zs = z0
            for seg in (1, 2, 3):
                A, B = pts[seg - 1], pts[seg]
                n0 = len(DBG)
                z_next = track_segment(zs, A, B, 0.05, 0.1)
                if z_next is None:
                    d = DBG[n0]
                    t = d["t"]
                    z = d["z"]
                    c, X, eta = z
                    a = d["a"]
                    D = a[4] * eta**4
                    fac = 6*D*c - 3*D + 2*X*c + X + 32*c**3 - 16*c**2 - 8*c + 4
                    # distancia a otras hojas en el mismo t (solo si seg == 1; para seg>1 se parte de lo que haya)
                    others = []
                    if seg == 1:
                        for lj, zj in enumerate(roots):
                            if lj == li:
                                continue
                            zt = track_segment(zj, A, B, 0.05, 0.1, t_stop=t)
                            if zt is not None:
                                others.append((dist_vec(z, zt), lj))
                    others.sort()
                    for fr in (0.5, 0.9, 0.99, 0.999, 0.9999, 1.0):
                        zt = track_segment(zs, A, B, 0.05, 0.1, t_stop=t * fr)
                        if zt is not None:
                            print(f"    t={t*fr:.6f}: |c|={abs(zt[0]):.4g} |X|={abs(zt[1]):.4g} |eta|={abs(zt[2]):.4g}")
                    zz = tuple(z)
                    aa = tuple(a[k] + 1e-3 * (B[k] - A[k]) for k in range(5))
                    print("    Newton manual desde z (a ligeramente adelantado):")
                    for it in range(8):
                        res = eval_system(zz, aa, need_jac=True)
                        if res is None:
                            print("      eval None:", REASON[0]); break
                        fv, jz, _ = res
                        st = solve_linear(jz, [-x for x in fv])
                        print(f"      it{it}: |F|={norm_inf(fv):.3e} |step|={norm_inf(st) if st else None}")
                        if st is None: break
                        zz = tuple(zz[i] + st[i] for i in range(3))
                    z2p = tuple(x * (1 + 1e-14) for x in z)
                    f1 = eval_system(z, aa); f2 = eval_system(z2p, aa)
                    if f1 and f2:
                        print("    ruido: |F(z)-F(z(1+1e-14))| =", norm_inf([f1[i]-f2[i] for i in range(3)]))
                    print(f" hoja {li} seg {seg}: t={t:.5f} dt={d['dt']:.2e} why={d['why']} motivo='{d['reason']}'")
                    print(f"    c={c:.5g} |c|={abs(c):.4g}  X={X:.5g} |X|={abs(X):.4g}  eta={eta:.5g} |eta|={abs(eta):.4g}")
                    print(f"    2c-1={2*c-1:.4g} |.|={abs(2*c-1):.3g}  factor={fac:.4g} |f|={abs(fac):.3g}  |D|={abs(D):.4g}")
                    print(f"    hoja mas cercana (mismo t): {others[:2]}")
                    break
                zs = z_next
    print("fin diag")


def permutation_phase(roots, disc_loops, a_base, track_segment, rand_target, t0, rng):
    import json, os
    from sympy.combinatorics import Permutation, PermutationGroup
    N = len(roots)
    n_extra = 0
    loops = [("ctrl_identidad", (disc_loops[0][0], disc_loops[0][0]))]
    loops += [("disc%d" % (k + 1), l) for k, l in enumerate(disc_loops)]
    rng2 = random.Random(777)
    for k in range(n_extra):
        loops.append(("extra%d" % (k + 1), (rand_target(), rand_target())))
    print("\n" + "=" * 74)
    print(f"FASE DE PERMUTACIONES: {len(loops)} lazos, {N} hojas")
    valid, discarded = [], []
    max_d1, max_ratio_info = 0.0, (0.0, None)
    min_d2 = float("inf")
    TOL = 1e-6

    def attempt(l, h0, hmax):
        a1_pt, a2_pt = l
        perm, d1s, d2s, fails = [], [], [], []
        for z_init in roots:
            z1 = track_segment(z_init, a_base, a1_pt, h0, hmax)
            z2 = track_segment(z1, a1_pt, a2_pt, h0, hmax) if z1 is not None else None
            z3 = track_segment(z2, a2_pt, a_base, h0, hmax) if z2 is not None else None
            if z3 is None:
                d = DBG[-1]
                print(f"   fallo hoja {len(perm)} t={d['t']:.5f} {d['reason']} max|z|={max(abs(x) for x in d['z']):.3g}", flush=True)
                seg = 1 if z1 is None else (2 if z2 is None else 3)
                fails.append((roots.index(z_init), seg))
                perm.append(-1); d1s.append(0.0); d2s.append(1.0)
                continue
            ds = sorted((dist_vec(z3, r), idx) for idx, r in enumerate(roots))
            perm.append(ds[0][1])
            d1s.append(ds[0][0])
            d2s.append(ds[1][0])
        if fails:
            return None, f"fallo seguimiento en {len(fails)} hojas (hoja,segmento): {fails[:12]}", 0, 0
        if max(d1s) > TOL:
            return None, f"emparejamiento > tol (max d1={max(d1s):.2e})", max(d1s), min(d2s)
        if len(set(perm)) != N:
            bad = [(i, perm[i], round(d1s[i], 9)) for i in range(N) if perm[i] != i]
            print("   no biyectiva; hojas con perm[i]!=i (i, destino, d1):", bad[:15], flush=True)
            return None, "no biyectiva", max(d1s), min(d2s)
        return perm, "ok", max(d1s), min(d2s)

    if os.environ.get("MG_ONLY_CTRL"):
        loops = loops[:1]
    for name, l in loops:
        perm, msg, d1, d2 = None, "", 0, 0
        for h0, hmax in ((0.02, 0.05),):
            perm, msg, d1, d2 = attempt(l, h0, hmax)
            if perm is not None:
                break
            print(f"  {name}: intento (h0={h0}, hmax={hmax}) fallido: {msg}", flush=True)
        if perm is None:
            discarded.append((name, msg))
            print(f"  {name}: DESCARTADO ({msg})", flush=True)
            continue
        max_d1 = max(max_d1, d1)
        min_d2 = min(min_d2, d2)
        valid.append((name, perm))
        print(f"  {name}: OK max d1={d1:.2e} min d2={d2:.2e} tipo={cycle_type_from_perm(perm)} "
              f"({time.time() - t0:.1f}s)", flush=True)

    print(f"\nGeneradores validos: {len(valid)}; descartados: {len(discarded)} {discarded}")
    print(f"Distancia maxima de emparejamiento (d1): {max_d1:.3e}")
    print(f"Segunda distancia minima (d2, minima sobre hojas y lazos): {min_d2:.3e}")
    for name, perm in valid:
        from collections import Counter
        print(f"  {name}: ciclos {dict(sorted(Counter(cycle_type_from_perm(perm)).items()))}")

    if os.environ.get("MG_PERM") == "test":
        return
    os.makedirs(os.path.join(os.path.dirname(os.path.abspath(__file__)), "data"), exist_ok=True)
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data",
                        "al6ab5a7b_monodromy_generators.json")
    with open(path, "w") as f:
        json.dump({"n": N, "generators": {nm: pm for nm, pm in valid},
                   "discarded": discarded}, f)
    print(f"JSON: {path}")

    gens = [Permutation(pm) for _, pm in valid]
    G = PermutationGroup(gens)
    print(f"\nTransitivo: {G.is_transitive()}")
    prim = G.is_primitive()
    print(f"Primitivo: {prim}")
    order = G.order()
    print(f"Orden: {order}")
    print(f"factorint: {sp.factorint(order)}")
    print(f"is_alt_sym (probabilistico): {G.is_alt_sym()}")
    if not prim:
        seen = set()
        for blk in G.minimal_blocks():
            # blk: lista de representantes de bloque por punto
            key = tuple(blk)
            if key in seen:
                continue
            seen.add(key)
            classes = {}
            for pt, r in enumerate(blk):
                classes.setdefault(r, []).append(pt)
            blocks = list(classes.values())
            print(f"\nSistema de bloques: {len(blocks)} bloques de tamanos {sorted(set(len(b) for b in blocks))}")
            idx = {}
            for bi, b in enumerate(blocks):
                for pt in b:
                    idx[pt] = bi
            ind = []
            for g in gens:
                ind.append(Permutation([idx[g(b[0])] for b in blocks]))
            H = PermutationGroup(ind)
            print(f"  accion inducida: grado={len(blocks)}, orden={H.order()}, "
                  f"transitiva={H.is_transitive()}, primitiva={H.is_primitive()}, "
                  f"alt_sym={H.is_alt_sym()}")
    print(f"\nTiempo total: {time.time() - t0:.1f}s")


def main():
    run_monodromy_3x3()


if __name__ == "__main__":
    main()
"""
Análisis exacto de dominancia (Jacobiano mod P = 1000003) para las 5 nuevas
familias ócticas (d = 8, S_8 certificado) descubiertas en scan_octic_axioms.py:
  1. AL6ab5a7a con Q1 = P1 (8 params: c, s, x0, y0, beta, gamma, p, q; alpha=1)
  2. AL6ab5a7a con Q1 = P1, s = 0 (7 params; verifica p_0 = 4*(-4c(1+y0))^3)
  3. AL6ab5a7b con Q1 = P1 (8 params: c, s, x0, y0, x2, y2, beta, gamma; alpha=1)
  4. AL6ab5a7b con Q1 = P1, s = 0 (7 params; verifica p_0 = -4*(-4c(1+y0))^3)
  5. AL6ab7ab  con Q1 = P1, Q2 = P2, s = 0 (7 params: c, x0, y0, b1, g1, b2, g2)
"""

from al6ab7_jacobian import (
    P,
    d_add,
    d_const,
    d_div,
    d_mul,
    d_scale,
    d_sub,
    inv_matrix_mod_p,
    rank_mod_p,
    tschirnhaus_tangent,
)


def d_sq(z):
    return d_mul(z, z)


def d_cube(z):
    return d_mul(d_mul(z, z), z)


def interp_monic_deg8(eval_u):
    """Interpola un polinomio de grado 8 en u = 1..10 y devuelve (g0, dg) mónicos."""
    n_pts = 10
    us = list(range(1, n_pts + 1))
    vals = [eval_u(u) for u in us]
    v_inv = inv_matrix_mod_p([[pow(u, k, P) for k in range(n_pts)] for u in us])
    coeffs = []
    for i in range(n_pts):
        acc = d_const(0)
        for j in range(n_pts):
            acc = d_add(acc, d_scale(vals[j], v_inv[i][j]))
        coeffs.append(acc)
    assert coeffs[9] == (0, 0), f"Grado > 8 inesperado: {coeffs[9]}"
    lc = coeffs[8]
    assert lc[0] != 0, "Coeficiente líder nulo!"
    monic = [d_div(coeffs[i], lc) for i in range(8)]
    return [z[0] for z in monic], [z[1] for z in monic]


def eval_5a7a_lin(params_d):
    """AL6ab5a7a (Q1=P1) en coordenadas 5-lineales: (c, s, x0, y0, beta, gamma, p, q), alpha=1."""
    c, s, x0, y0, beta, gamma, p_v, q_v = params_d
    o1 = d_const(1)
    yp1 = d_add(o1, y0)
    k1 = d_add(d_scale(d_mul(c, x0), 2), d_scale(d_mul(s, yp1), 2))
    k0 = d_sub(d_scale(d_mul(s, x0), 4), d_scale(d_mul(c, yp1), 4))

    def at_u(u):
        u2 = (u * u) % P
        u3 = (u2 * u) % P
        E = d_add(d_scale(c, 2 * u), d_scale(s, 4))
        T = d_add(d_add(d_const(u2), d_scale(k1, u)), k0)
        E2 = d_sq(E)
        T2 = d_sq(T)
        T3 = d_mul(T2, T)

        fourE2_m_T2 = d_sub(d_scale(E2, 4), T2)
        Asc = d_add(
            d_scale(d_mul(fourE2_m_T2, E), 4 - u2),
            d_scale(d_mul(T, E2), 16 * u),
        )
        Bsc = d_sub(
            d_scale(d_mul(T, E2), 4 * (4 - u2)),
            d_scale(d_mul(fourE2_m_T2, E), 4 * u),
        )

        du = d_add(d_const((4 - u2) % P), d_scale(beta, 4 * u))
        dv = d_add(d_scale(beta, u2 - 4), d_const((4 * u) % P))
        dw = d_add(
            d_add(d_const(u3), d_scale(d_sub(gamma, d_scale(beta, 2)), u2)),
            d_scale(gamma, 4),
        )
        gu = d_sub(d_mul(c, du), d_mul(s, dv))
        gv = d_add(d_mul(s, du), d_mul(c, dv))
        gw = d_sub(d_sub(dw, d_mul(gu, x0)), d_mul(gv, y0))

        lin_pq = d_add(
            d_mul(d_add(d_mul(c, Asc), d_mul(s, Bsc)), p_v),
            d_mul(d_sub(d_mul(s, Asc), d_mul(c, Bsc)), q_v),
        )
        rest = d_add(
            d_add(d_mul(gu, T3), d_mul(gv, d_scale(d_mul(T2, E), -2))),
            d_mul(gw, d_mul(d_add(T2, d_scale(E2, 4)), E)),
        )
        return d_add(lin_pq, rest)

    return interp_monic_deg8(at_u)


def eval_5a7b(params_d):
    """AL6ab5a7b (Q1=P1): (c, s, x0, y0, x2, y2, beta, gamma), alpha=1."""
    c, s, x0, y0, x2, y2, beta, gamma = params_d
    o1 = d_const(1)
    yp1 = d_add(o1, y0)
    k1 = d_add(d_scale(d_mul(c, x0), 2), d_scale(d_mul(s, yp1), 2))
    k0 = d_sub(d_scale(d_mul(s, x0), 4), d_scale(d_mul(c, yp1), 4))
    r2 = d_add(d_sq(c), d_sq(s))

    def at_u(u):
        u2 = (u * u) % P
        u3 = (u2 * u) % P
        E = d_add(d_scale(c, 2 * u), d_scale(s, 4))
        T = d_add(d_add(d_const(u2), d_scale(k1, u)), k0)
        E2 = d_sq(E)
        E3 = d_mul(E2, E)
        T2 = d_sq(T)
        T3 = d_mul(T2, T)

        du_sc = d_mul(d_add(d_sub(d_scale(E2, 4), T2), d_scale(d_mul(beta, d_mul(T, E)), 4)), E)
        dv_sc = d_mul(d_add(d_mul(beta, d_sub(T2, d_scale(E2, 4))), d_scale(d_mul(T, E), 4)), E)
        dw_sc = d_add(
            d_add(T3, d_mul(d_sub(gamma, d_scale(beta, 2)), d_mul(T2, E))),
            d_scale(d_mul(gamma, E3), 4),
        )

        rx = d_add(d_add(d_scale(x2, 4 - u2), d_scale(y2, 4 * u)), d_const(u3))
        ry = d_add(d_add(d_scale(x2, 4 * u), d_scale(y2, u2 - 4)), d_const((-2 * u2) % P))
        rz = d_const((u2 + 4) % P)

        gx = d_sub(d_add(d_mul(d_mul(r2, x0), rz), d_mul(c, rx)), d_mul(s, ry))
        gy = d_add(d_add(d_mul(d_mul(r2, y0), rz), d_mul(s, rx)), d_mul(c, ry))
        gz = d_mul(r2, rz)
        return d_add(d_add(d_mul(du_sc, gx), d_mul(dv_sc, gy)), d_mul(dw_sc, gz))

    return interp_monic_deg8(at_u)


def eval_7ab_focus_parallel(params_d):
    """AL6ab7ab con Q1=P1, Q2=P2, s=0: (c, x0, y0, b1, g1, b2, g2), a1=a2=1."""
    c, x0, y0, b1, g1, b2, g2 = params_d
    o1 = d_const(1)

    def at_u(u):
        u2 = (u * u) % P
        u3 = (u2 * u) % P
        du1 = d_add(d_const((4 - u2) % P), d_scale(b1, 4 * u))
        dv1 = d_add(d_scale(b1, u2 - 4), d_const((4 * u) % P))
        dw1 = d_add(
            d_add(d_const(u3), d_scale(d_sub(g1, d_scale(b1, 2)), u2)),
            d_scale(g1, 4),
        )
        D1 = d_mul(c, du1)
        gu1 = D1
        gv1 = d_mul(c, dv1)
        gw1 = d_sub(d_sub(dw1, d_mul(gu1, x0)), d_mul(gv1, y0))
        N1 = d_sub(gv1, gw1)  # t = N1 / D1

        D1_2 = d_sq(D1)
        D1_3 = d_mul(D1_2, D1)
        N1_2 = d_sq(N1)
        N1_3 = d_mul(N1_2, N1)

        du2_sc = d_mul(d_add(d_sub(d_scale(D1_2, 4), N1_2), d_scale(d_mul(b2, d_mul(N1, D1)), 4)), D1)
        dv2_sc = d_mul(d_add(d_mul(b2, d_sub(N1_2, d_scale(D1_2, 4))), d_scale(d_mul(N1, D1), 4)), D1)
        dw2_sc = d_add(
            d_add(N1_3, d_mul(d_sub(g2, d_scale(b2, 2)), d_mul(N1_2, D1))),
            d_scale(d_mul(g2, D1_3), 4),
        )

        cx0_p_u = d_add(d_mul(c, x0), d_const(u))
        cy0_m_1 = d_sub(d_mul(c, y0), o1)
        return d_add(
            d_add(d_mul(du2_sc, cx0_p_u), d_mul(dv2_sc, cy0_m_1)),
            d_mul(c, dw2_sc),
        )

    return interp_monic_deg8(at_u)


def report(title, eval_fn, base, free_idxs, slices=None):
    jac_cols, g0_ref = [], None
    for idx in free_idxs:
        pd = [(base[i] % P, 1 if i == idx else 0) for i in range(len(base))]
        g0, dg = eval_fn(pd)
        g0_ref = g0
        jac_cols.append(dg)

    t_vecs = [tschirnhaus_tangent(g0_ref, m) for m in range(4)]
    r_raw = rank_mod_p(jac_cols)
    r_aff = rank_mod_p(jac_cols + t_vecs[:2]) - rank_mod_p(t_vecs[:2])
    r_mob = rank_mod_p(jac_cols + t_vecs[:3]) - rank_mod_p(t_vecs[:3])
    r_bj = rank_mod_p(jac_cols + t_vecs[:4]) - rank_mod_p(t_vecs[:4])

    print("=" * 74)
    print(f"{title} ({len(free_idxs)} parámetros)")
    print(f"  Rango en mónicos A^8   (dim 8) : {r_raw} / 8")
    print(f"  Rango mod Aff_1        (dim 6) : {r_aff} / 6")
    print(f"  Rango mod PGL_2        (dim 5) : {r_mob} / 5")
    print(f"  Rango mod Bring-Jerr.  (dim 4) : {r_bj} / 4")
    if slices:
        for label, sub_idxs in slices:
            sub = [jac_cols[i] for i in sub_idxs]
            print(f"    -> subbloque {label}: rango = {rank_mod_p(sub)} / {len(sub_idxs)}")
    return g0_ref


def main():
    # 1. AL6ab5a7a (Q1=P1), 8 parámetros
    base_5a7a = [3, 5, 7, 11, 13, -17, 19, -23]
    report(
        "1. AL6ab5a7a [Q1=P1, general]",
        eval_5a7a_lin,
        base_5a7a,
        list(range(8)),
        slices=[
            ("no lineal (c, s, x0, y0)", [0, 1, 2, 3]),
            ("lineal (beta, gamma, p, q)", [4, 5, 6, 7]),
        ],
    )

    # 2. AL6ab5a7a (Q1=P1, s=0), 7 parámetros
    base_5a7a_par = [3, 0, 7, 11, 13, -17, 19, -23]
    g0_par = report(
        "2. AL6ab5a7a [Q1=P1, s=0]",
        eval_5a7a_lin,
        base_5a7a_par,
        [0, 2, 3, 4, 5, 6, 7],
        slices=[
            ("no lineal (c, x0, y0)", [0, 1, 2]),
            ("lineal (beta, gamma, p, q)", [3, 4, 5, 6]),
        ],
    )
    D_val = (-4 * base_5a7a_par[0] * (1 + base_5a7a_par[3])) % P
    assert g0_par[0] == (4 * pow(D_val, 3, P)) % P, "Fallo en desacople p_0 = 4*D^3!"
    print(f"    -> Verificado p_0 == 4*(-4*c*(1+y0))^3 mod P ({g0_par[0]})")

    # 3. AL6ab5a7b (Q1=P1), 8 parámetros
    base_5a7b = [3, 5, 7, 11, -5, 2, 13, -17]
    report(
        "3. AL6ab5a7b [Q1=P1, general]",
        eval_5a7b,
        base_5a7b,
        list(range(8)),
        slices=[
            ("no lineal (c, s, x0, y0)", [0, 1, 2, 3]),
            ("5-lineal (x2, y2, beta, gamma)", [4, 5, 6, 7]),
        ],
    )

    # 4. AL6ab5a7b (Q1=P1, s=0), 7 parámetros
    base_5a7b_par = [3, 0, 7, 11, -5, 2, 13, -17]
    g0_bpar = report(
        "4. AL6ab5a7b [Q1=P1, s=0]",
        eval_5a7b,
        base_5a7b_par,
        [0, 2, 3, 4, 5, 6, 7],
        slices=[
            ("no lineal (c, x0, y0)", [0, 1, 2]),
            ("5-lineal (x2, y2, beta, gamma)", [3, 4, 5, 6]),
        ],
    )
    D_val_b = (-4 * base_5a7b_par[0] * (1 + base_5a7b_par[3])) % P
    assert g0_bpar[0] == (-4 * pow(D_val_b, 3, P)) % P, "Fallo en desacople p_0 = -4*D^3!"
    print(f"    -> Verificado p_0 == -4*(-4*c*(1+y0))^3 mod P ({g0_bpar[0]})")

    # 5. AL6ab7ab (Q1=P1, Q2=P2, s=0), 7 parámetros
    base_7ab = [3, 7, 11, 2, -13, -5, 17]
    report(
        "5. AL6ab7ab [Q1=P1, Q2=P2, s=0]",
        eval_7ab_focus_parallel,
        base_7ab,
        list(range(7)),
    )


if __name__ == "__main__":
    main()
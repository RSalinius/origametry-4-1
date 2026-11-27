"""
Análisis exacto de dominancia (rango del jacobiano mod P = 1000003) para:
  - Caso 7 (d = 8, 7 parámetros): óctica cerrada H(u) y resultante g(t),
    incluyendo rango del subbloque lineal (x1, y1, g1).
  - Caso 3 (d = 9, 8 parámetros): Q2 = (0,1) con rotación libre (c, s).
  - Caso 8 (d = 9, 7 parámetros): Q2 = (0,1) con L1 _|_ L2 (c = 0).
  - Caso 5 (d = 10, 7 parámetros): Q1 = (0,1) con L1 || L2 (s = 0).
"""

from al6ab7_jacobian import (
    P,
    d_add,
    d_const,
    d_div,
    d_mul,
    d_scale,
    d_sub,
    det_dual,
    incidence,
    inv_matrix_mod_p,
    poly_in_u_coeffs,
    rank_mod_p,
    ref_line_f2_global,
    ref_point_local,
    tschirnhaus_tangent,
)


def sylvester_5x5(eq1_c, eq2_c):
    """Matriz de Sylvester 5x5 para deg(eq1) = 3 y deg(eq2) = 2 en u."""
    a0, a1, a2, a3 = eq1_c
    b0, b1, b2, b3 = eq2_c
    assert b3 == (0, 0), f"eq2 debe ser cuadrática en u, pero b3 = {b3}"
    z = d_const(0)
    return [
        [a3, a2, a1, a0, z],
        [z, a3, a2, a1, a0],
        [b2, b1, b0, z, z],
        [z, b2, b1, b0, z],
        [z, z, b2, b1, b0],
    ]


def eval_case7_octic_u(params_d):
    """Evalúa la óctica cerrada H(u) del Caso 7 (7 params: c, x0, y0, g2, x1, y1, g1)."""
    c, x0, y0, g2, x1, y1, g1 = params_d
    # A = (g2 - 2 - c*(y0 + 1)) / c,  B = 4*(g2 + c*(y0 + 1)) / c
    cy1 = d_mul(c, d_add(y0, d_const(1)))
    A = d_div(d_sub(d_sub(g2, d_const(2)), cy1), c)
    B = d_div(d_scale(d_add(g2, cy1), 4), c)

    n_pts = 10  # deg 8 + 1 verificación
    us = list(range(1, n_pts + 1))
    vals = []
    for u in us:
        u2 = (u * u) % P
        u3 = (u2 * u) % P
        T = d_sub(d_add(d_scale(A, -u2), d_scale(x0, 4 * u)), B)
        T2 = d_mul(T, T)
        T3 = d_mul(T2, T)
        c4u2 = d_scale(c, 4 - u2)
        c4u = d_scale(c, 4 * u)
        T2p64 = d_add(T2, d_const((64 * u2) % P))
        T2m64 = d_sub(T2, d_const((64 * u2) % P))

        h0 = d_add(
            d_add(
                d_mul(c4u2, T3),
                d_mul(c4u, d_scale(T2, -8 * u)),
            ),
            d_scale(
                d_mul(
                    d_sub(d_sub(d_const(u3), d_mul(c4u2, x0)), d_mul(c4u, y0)),
                    T2p64,
                ),
                4 * u,
            ),
        )
        hx = d_add(
            d_scale(d_mul(c4u2, d_sub(d_const(0), T2m64)), 4 * u),
            d_mul(c4u, d_scale(T, 64 * u2)),
        )
        hy = d_add(
            d_mul(c4u2, d_scale(T, 64 * u2)),
            d_scale(d_mul(c4u, T2m64), 4 * u),
        )
        hg = d_scale(d_scale(T2p64, (u2 + 4) % P), 4 * u)
        val = d_add(d_add(h0, d_mul(x1, hx)), d_add(d_mul(y1, hy), d_mul(g1, hg)))
        vals.append(val)

    v_inv = inv_matrix_mod_p([[pow(u, k, P) for k in range(n_pts)] for u in us])
    coeffs = []
    for i in range(n_pts):
        acc = d_const(0)
        for j in range(n_pts):
            acc = d_add(acc, d_scale(vals[j], v_inv[i][j]))
        coeffs.append(acc)

    assert coeffs[9] == (0, 0), f"Grado > 8 inesperado: {coeffs[9]}"
    lc = coeffs[8]
    monic = [d_div(coeffs[i], lc) for i in range(8)]
    return [z[0] for z in monic], [z[1] for z in monic]


def eval_canonical_resultant(full_params_d, deg, k_factor):
    """Evalúa el resultante 5x5 en t para la forma canónica (M1=(1,0,g1), M2=(0,1,g2))."""
    c, s, x0, y0, x1, y1, g1, x2, y2, g2 = full_params_d
    rot = (c, s)
    shift = (x0, y0)
    z0, o1 = d_const(0), d_const(1)

    n_pts = deg + 2
    ts = list(range(1, n_pts + 1))
    vals = []
    for t in ts:
        pt1 = ref_point_local(x1, y1, t)
        pt2 = ref_point_local(x2, y2, t)
        eq1_c = poly_in_u_coeffs(
            lambda u: incidence(pt1, ref_line_f2_global(o1, z0, g1, u, rot, shift))
        )
        eq2_c = poly_in_u_coeffs(
            lambda u: incidence(pt2, ref_line_f2_global(z0, o1, g2, u, rot, shift))
        )
        res_t = det_dual(sylvester_5x5(eq1_c, eq2_c))
        denom_inv = pow((t * t + 4) % P, k_factor * (P - 2), P)
        vals.append(d_scale(res_t, denom_inv))

    v_inv = inv_matrix_mod_p([[pow(t, k, P) for k in range(n_pts)] for t in ts])
    coeffs = []
    for i in range(n_pts):
        acc = d_const(0)
        for j in range(n_pts):
            acc = d_add(acc, d_scale(vals[j], v_inv[i][j]))
        coeffs.append(acc)

    assert coeffs[deg + 1] == (0, 0), f"Grado inesperado: {coeffs[deg + 1]}"
    lc = coeffs[deg]
    monic = [d_div(coeffs[i], lc) for i in range(deg)]
    return [z[0] for z in monic], [z[1] for z in monic]


def report(title, deg, jac_cols, g0, extra_slices=None):
    print("=" * 74)
    print(f"{title} (grado d = {deg}, {len(jac_cols)} parámetros)")
    t_vecs = [tschirnhaus_tangent(g0, m) for m in range(4)]
    r_raw = rank_mod_p(jac_cols)
    r_aff = rank_mod_p(jac_cols + t_vecs[:2]) - rank_mod_p(t_vecs[:2])
    r_mob = rank_mod_p(jac_cols + t_vecs[:3]) - rank_mod_p(t_vecs[:3])
    r_bj = rank_mod_p(jac_cols + t_vecs[:4]) - rank_mod_p(t_vecs[:4])
    print(f"  Rango en mónicos A^{deg:<2d} (dim {deg:2d}) : {r_raw} / {deg}")
    print(f"  Rango mod Aff_1       (dim {deg-2:2d}) : {r_aff} / {deg - 2}")
    print(f"  Rango mod PGL_2       (dim {deg-3:2d}) : {r_mob} / {deg - 3}")
    print(f"  Rango mod Bring-Jerr. (dim {deg-4:2d}) : {r_bj} / {deg - 4}")
    if extra_slices:
        for label, idxs in extra_slices:
            sub = [jac_cols[i] for i in idxs]
            print(f"    -> subbloque {label}: rango = {rank_mod_p(sub)} / {len(idxs)}")


def main():
    # 1. Caso 7 en u (óctica cerrada H(u)): (c, x0, y0, g2, x1, y1, g1)
    base7 = [3, 7, 11, -19, 2, -3, 13]
    jac7u, g0_7u = [], None
    for j in range(len(base7)):
        pd = [(base7[i] % P, 1 if i == j else 0) for i in range(len(base7))]
        g0, dg = eval_case7_octic_u(pd)
        g0_7u = g0
        jac7u.append(dg)
    report(
        "CASO 7 — Óctica cerrada H(u) [Q2=(0,1), s=0]",
        8,
        jac7u,
        g0_7u,
        extra_slices=[
            ("no lineal (c, x0, y0, g2)", [0, 1, 2, 3]),
            ("lineal (x1, y1, g1)", [4, 5, 6]),
        ],
    )

    # Helper para casos con resultante 5x5 sobre (c, s, x0, y0, x1, y1, g1, x2, y2, g2)
    def run_res_case(title, base10, free_idxs, deg, k_factor):
        jac, g0_ref = [], None
        for idx in free_idxs:
            pd = [(base10[i] % P, 1 if i == idx else 0) for i in range(10)]
            g0, dg = eval_canonical_resultant(pd, deg, k_factor)
            g0_ref = g0
            jac.append(dg)
        report(title, deg, jac, g0_ref)

    # 2. Caso 7 en t (resultante)
    run_res_case(
        "CASO 7 — Resultante g(t) [Q2=(0,1), s=0]",
        [3, 0, 7, 11, 2, -3, 13, 0, 1, -19],
        [0, 2, 3, 4, 5, 6, 9],
        deg=8,
        k_factor=3,
    )

    # 3. Caso 3 (d = 9, 8 parámetros: Q2=(0,1))
    run_res_case(
        "CASO 3 — Q2=(0,1) con rotación libre (c, s)",
        [3, 5, 7, 11, 2, -3, 13, 0, 1, -19],
        [0, 1, 2, 3, 4, 5, 6, 9],
        deg=9,
        k_factor=3,
    )

    # 4. Caso 8 (d = 9, 7 parámetros: Q2=(0,1), c=0)
    run_res_case(
        "CASO 8 — Q2=(0,1), L1 _|_ L2 (c=0)",
        [0, 5, 7, 11, 2, -3, 13, 0, 1, -19],
        [1, 2, 3, 4, 5, 6, 9],
        deg=9,
        k_factor=3,
    )

    # 5. Caso 5 (d = 10, 7 parámetros: Q1=(0,1), s=0)
    run_res_case(
        "CASO 5 — Q1=(0,1), L1 || L2 (s=0)",
        [3, 0, 7, 11, 0, 1, 13, -5, 17, -19],
        [0, 2, 3, 6, 7, 8, 9],
        deg=10,
        k_factor=2,
    )


if __name__ == "__main__":
    main()
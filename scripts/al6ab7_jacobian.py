"""
Cálculo exacto del rango del jacobiano de AL6ab7aa (d=11) y AL6ab7ab (d=15)
sobre F_P usando números duales (a + b*eps, eps^2 = 0).
Determina si la familia geométrica (12 parámetros) es localmente dominante
sobre el espacio de polinomios mónicos, módulo Aff_1, PGL_2 y Bring-Jerrard.
"""

P = 1_000_003


# --- Aritmética de números duales sobre F_P ---
def d_const(a):
    return (a % P, 0)


def d_add(x, y):
    return ((x[0] + y[0]) % P, (x[1] + y[1]) % P)


def d_sub(x, y):
    return ((x[0] - y[0]) % P, (x[1] - y[1]) % P)


def d_mul(x, y):
    return ((x[0] * y[0]) % P, (x[0] * y[1] + x[1] * y[0]) % P)


def d_inv(x):
    inv0 = pow(x[0], P - 2, P)
    return (inv0, (-x[1] * inv0 * inv0) % P)


def d_div(x, y):
    return d_mul(x, d_inv(y))


def d_scale(x, c):
    c %= P
    return ((x[0] * c) % P, (x[1] * c) % P)


# --- Álgebra lineal exacta sobre F_P ---
def inv_matrix_mod_p(mat):
    n = len(mat)
    aug = [[mat[i][j] % P for j in range(n)] + [1 if i == j else 0 for j in range(n)]
           for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = pow(aug[col][col], P - 2, P)
        aug[col] = [(v * inv_p) % P for v in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [(aug[r][c] - fac * aug[col][c]) % P for c in range(2 * n)]
    return [row[n:] for row in aug]


def rank_mod_p(cols):
    """Rango de una matriz dada como lista de columnas sobre F_P."""
    if not cols:
        return 0
    nrows = len(cols[0])
    ncols = len(cols)
    mat = [[cols[j][i] % P for j in range(ncols)] for i in range(nrows)]
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, nrows):
            if mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv_p = pow(mat[r][c], P - 2, P)
        mat[r] = [(v * inv_p) % P for v in mat[r]]
        for i in range(nrows):
            if i != r and mat[i][c] != 0:
                fac = mat[i][c]
                mat[i] = [(mat[i][k] - fac * mat[r][k]) % P for k in range(ncols)]
        r += 1
        if r == nrows:
            break
    return r


def det_dual(mat):
    """Determinante exacto de una matriz n x n sobre F_P[eps]/(eps^2)."""
    n = len(mat)
    a = [[mat[i][j] for j in range(n)] for i in range(n)]
    det = d_const(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if a[r][col][0] != 0), None)
        if piv is None:
            return d_const(0)
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            det = d_sub(d_const(0), det)
        pv = a[col][col]
        det = d_mul(det, pv)
        inv_pv = d_inv(pv)
        for r in range(col + 1, n):
            if a[r][col] != (0, 0):
                fac = d_mul(a[r][col], inv_pv)
                for k in range(col, n):
                    a[r][k] = d_sub(a[r][k], d_mul(fac, a[col][k]))
    return det


# --- Geometría dual de AL6ab7 en números duales ---
def ref_point_local(x, y, t):
    t2 = (t * t) % P
    t3 = (t2 * t) % P
    d = d_const((t2 + 4) % P)
    xn = d_add(d_add(d_scale(x, 4 - t2), d_scale(y, 4 * t)), d_const(t3))
    yn = d_add(d_add(d_scale(x, 4 * t), d_scale(y, t2 - 4)), d_const(-2 * t2))
    return xn, yn, d


def ref_line_local(a, b, g, t):
    t2 = (t * t) % P
    t3 = (t2 * t) % P
    u = d_add(d_scale(a, 4 - t2), d_scale(b, 4 * t))
    v = d_add(d_scale(b, t2 - 4), d_scale(a, 4 * t))
    w = d_add(d_add(d_scale(a, t3), d_scale(b, -2 * t2)), d_scale(g, t2 + 4))
    return u, v, w


def ref_point_f2_global(x2, y2, u_val, rot, shift):
    c, s = rot
    x0, y0 = shift
    r2 = d_add(d_mul(c, c), d_mul(s, s))
    xb, yb, db = ref_point_local(x2, y2, u_val)
    r2db = d_mul(r2, db)
    xg = d_add(d_mul(r2db, x0), d_sub(d_mul(c, xb), d_mul(s, yb)))
    yg = d_add(d_mul(r2db, y0), d_add(d_mul(s, xb), d_mul(c, yb)))
    return xg, yg, r2db


def ref_line_f2_global(a2, b2, g2, u_val, rot, shift):
    c, s = rot
    x0, y0 = shift
    ub, vb, wb = ref_line_local(a2, b2, g2, u_val)
    ug = d_sub(d_mul(c, ub), d_mul(s, vb))
    vg = d_add(d_mul(s, ub), d_mul(c, vb))
    wg = d_sub(wb, d_add(d_mul(ug, x0), d_mul(vg, y0)))
    return ug, vg, wg


def incidence(pt, line):
    return d_add(d_add(d_mul(line[0], pt[0]), d_mul(line[1], pt[1])), d_mul(line[2], pt[2]))


V4_INV = inv_matrix_mod_p([[pow(u, k, P) for k in range(4)] for u in range(4)])


def poly_in_u_coeffs(eval_fn):
    """Interpola coeficientes [c0, c1, c2, c3] en u desde u = 0,1,2,3."""
    vals = [eval_fn(u) for u in range(4)]
    coeffs = []
    for i in range(4):
        acc = d_const(0)
        for j in range(4):
            acc = d_add(acc, d_scale(vals[j], V4_INV[i][j]))
        coeffs.append(acc)
    return coeffs  # [c0, c1, c2, c3]


def sylvester_6x6(p_coeffs, q_coeffs):
    a0, a1, a2, a3 = p_coeffs
    b0, b1, b2, b3 = q_coeffs
    z = d_const(0)
    return [
        [a3, a2, a1, a0, z, z],
        [z, a3, a2, a1, a0, z],
        [z, z, a3, a2, a1, a0],
        [b3, b2, b1, b0, z, z],
        [z, b3, b2, b1, b0, z],
        [z, z, b3, b2, b1, b0],
    ]


def eval_monic_poly(mode, params_dual, deg, k_factor):
    """Interpola el polinomio mónico de grado `deg` (con derivadas duales)."""
    c, s, x0, y0, q1x, q1y, b1, g1, q2x, q2y, b2, g2 = params_dual
    a1 = d_const(1)
    a2 = d_const(1)
    rot = (c, s)
    shift = (x0, y0)

    n_pts = deg + 2  # 1 punto extra para autoverificar que coeff[deg+1] == 0
    ts = list(range(1, n_pts + 1))
    vals = []
    for t in ts:
        pt1 = ref_point_local(q1x, q1y, t)
        eq1_c = poly_in_u_coeffs(
            lambda u: incidence(pt1, ref_line_f2_global(a1, b1, g1, u, rot, shift))
        )
        if mode == "AL6ab7aa":
            pt2 = ref_point_local(q2x, q2y, t)
            eq2_c = poly_in_u_coeffs(
                lambda u: incidence(pt2, ref_line_f2_global(a2, b2, g2, u, rot, shift))
            )
        else:
            line2 = ref_line_local(a2, b2, g2, t)
            eq2_c = poly_in_u_coeffs(
                lambda u: incidence(ref_point_f2_global(q2x, q2y, u, rot, shift), line2)
            )
        res_t = det_dual(sylvester_6x6(eq1_c, eq2_c))
        denom_inv = pow((t * t + 4) % P, k_factor * (P - 2), P)
        vals.append(d_scale(res_t, denom_inv))

    v_inv = inv_matrix_mod_p([[pow(t, k, P) for k in range(n_pts)] for t in ts])
    coeffs = []
    for i in range(n_pts):
        acc = d_const(0)
        for j in range(n_pts):
            acc = d_add(acc, d_scale(vals[j], v_inv[i][j]))
        coeffs.append(acc)

    assert coeffs[deg + 1] == (0, 0), f"Grado inesperado en {mode}: {coeffs[deg + 1]}"
    lc = coeffs[deg]
    assert lc[0] != 0, f"Coeficiente líder nulo en {mode}"
    monic = [d_div(coeffs[i], lc) for i in range(deg)]
    return [c_[0] for c_ in monic], [c_[1] for c_ in monic]


def poly_mod(num, den):
    """Resto de num(t) mod den(t) sobre F_P (den mónico, listas [c0, ..., cd])."""
    r = [x % P for x in num]
    d = len(den) - 1
    while len(r) > d:
        lc = r.pop()
        if lc != 0:
            shift = len(r) - d
            for i in range(d):
                r[shift + i] = (r[shift + i] - lc * den[i]) % P
    while len(r) < d:
        r.append(0)
    return r


def tschirnhaus_tangent(g0_monic, m):
    """Vector tangente de y = t + eps * t^m en el espacio de mónicos: t^m * g0'(t) mod g0(t)."""
    d = len(g0_monic)
    g = g0_monic + [1]
    gp = [(k * g[k]) % P for k in range(1, d + 1)]
    prod = [0] * m + gp
    return poly_mod(prod, g)


def analyze_jacobian(mode, deg, k_factor, base_params):
    print("=" * 72)
    print(f"ANÁLISIS DE DOMINANCIA (JACOBIANO EXACTO MOD {P}): {mode} (grado d = {deg})")
    jac_cols = []
    g0 = None
    for j in range(len(base_params)):
        params_d = [(base_params[i] % P, 1 if i == j else 0) for i in range(len(base_params))]
        g0_j, dg_j = eval_monic_poly(mode, params_d, deg, k_factor)
        if g0 is None:
            g0 = g0_j
        jac_cols.append(dg_j)

    r_raw = rank_mod_p(jac_cols)
    t_vecs = [tschirnhaus_tangent(g0, m) for m in range(4)]

    # Rango en el cociente = rank([J | orbit]) - rank(orbit)
    r_aff = rank_mod_p(jac_cols + t_vecs[:2]) - rank_mod_p(t_vecs[:2])
    r_mob = rank_mod_p(jac_cols + t_vecs[:3]) - rank_mod_p(t_vecs[:3])
    r_bj = rank_mod_p(jac_cols + t_vecs[:4]) - rank_mod_p(t_vecs[:4])

    print(f"  Parámetros geométricos libres       : {len(base_params)}")
    print(f"  Rango en mónicos A^{deg:<2d} (dim {deg:2d})   : {r_raw} / {deg}")
    print(f"  Rango mod Aff_1       (dim {deg-2:2d})   : {r_aff} / {deg - 2}")
    print(f"  Rango mod PGL_2       (dim {deg-3:2d})   : {r_mob} / {deg - 3}")
    print(f"  Rango mod Bring-Jerr. (dim {deg-4:2d})   : {r_bj} / {deg - 4}")


def main():
    # Punto base genérico (c, s, x0, y0, q1x, q1y, b1, g1, q2x, q2y, b2, g2)
    base = [3, 5, 7, 11, 13, -17, 19, -23, -29, 31, 37, -41]
    analyze_jacobian("AL6ab7aa", deg=11, k_factor=3, base_params=base)
    analyze_jacobian("AL6ab7ab", deg=15, k_factor=1, base_params=base)


if __name__ == "__main__":
    main()
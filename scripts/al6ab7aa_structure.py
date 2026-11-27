"""
Extrae el núcleo derecho (simetría 2D de parámetros) y el núcleo izquierdo
(restricción 1D sobre los 11 coeficientes mónicos) del jacobiano de AL6ab7aa.
"""

from al6ab7_jacobian import P, eval_monic_poly

PARAM_NAMES = ["c", "s", "x0", "y0", "q1x", "q1y", "b1", "g1", "q2x", "q2y", "b2", "g2"]


def nullspace_mod_p(mat):
    """Retorna base del núcleo derecho {v : mat * v = 0} sobre F_P."""
    nrows = len(mat)
    ncols = len(mat[0])
    a = [[mat[i][j] % P for j in range(ncols)] for i in range(nrows)]
    piv_cols = []
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, nrows) if a[i][c] != 0), None)
        if piv is None:
            continue
        a[r], a[piv] = a[piv], a[r]
        inv_p = pow(a[r][c], P - 2, P)
        a[r] = [(v * inv_p) % P for v in a[r]]
        for i in range(nrows):
            if i != r and a[i][c] != 0:
                fac = a[i][c]
                a[i] = [(a[i][k] - fac * a[r][k]) % P for k in range(ncols)]
        piv_cols.append(c)
        r += 1
        if r == nrows:
            break
    free_cols = [c for c in range(ncols) if c not in piv_cols]
    basis = []
    for fc in free_cols:
        vec = [0] * ncols
        vec[fc] = 1
        for row_idx, pc in enumerate(piv_cols):
            vec[pc] = (-a[row_idx][fc]) % P
        basis.append(vec)
    return basis


def fmt_mod(x):
    return x - P if x > P // 2 else x


def main():
    base = [3, 5, 7, 11, 13, -17, 19, -23, -29, 31, 37, -41]
    jac_cols = []
    for j in range(len(base)):
        params_d = [(base[i] % P, 1 if i == j else 0) for i in range(len(base))]
        _, dg = eval_monic_poly("AL6ab7aa", params_d, deg=11, k_factor=3)
        jac_cols.append(dg)

    # J es 11 x 12
    j_mat = [[jac_cols[c][r] for c in range(12)] for r in range(11)]
    j_t = [[j_mat[r][c] for r in range(11)] for c in range(12)]

    r_null = nullspace_mod_p(j_mat)
    l_null = nullspace_mod_p(j_t)

    print(f"Dimensión del núcleo derecho (simetría de parámetros): {len(r_null)}")
    for idx, v in enumerate(r_null):
        nonzero = [(PARAM_NAMES[i], fmt_mod(v[i])) for i in range(12) if v[i] != 0]
        print(f"  v_{idx + 1}: {nonzero}")

    print(f"\nDimensión del conúcleo (restricciones en A^11): {len(l_null)}")
    for idx, w in enumerate(l_null):
        nonzero = [(f"c_{i}", fmt_mod(w[i])) for i in range(11) if w[i] != 0]
        print(f"  w_{idx + 1}: {nonzero}")


if __name__ == "__main__":
    main()
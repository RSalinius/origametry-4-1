"""
Cálculo rápido y exacto del grado de la fibra inversa Phi^{-1}(Phi(theta_0))
para la óctica del Caso 7 sobre F_p:
  1. Elimina (c, s_xg, g1t, y1t) usando [u^8, u^0, u^7, u^1, u^6] (denominadores mínimos).
  2. Aprovecha que E_2 es cuadrática en x0 para eliminar x0 explícitamente
     por pseudodivisión -> sistema bivariado en (A, B).
  3. Limpia factores comunes por GCD bivariado sobre GF(p).
  4. Calcula base de Gröbner grevlex en (A, B) y extrae el eliminante mínimo en B
     mediante Krylov/FGLM (sin usar Gröbner lex).
"""

import time
import sympy as sp


def build_blocks(x0, A, B, u):
    T = -A * u**2 + 4 * x0 * u - B
    T2 = T**2
    T3 = T2 * T
    F0 = sp.expand(8 * u**2 * (u**2 + 4) * (T2 + 64 * u**2))
    Fc = sp.expand(
        2 * (4 - u**2) * T3
        - 64 * u**2 * T2
        - 4 * u * (T2 + 64 * u**2) * (2 * x0 * (4 - u**2) + u * (B - 4 * A - 8))
    )
    Fx = sp.expand(4 * u * (4 - u**2) * (64 * u**2 - T2) + 256 * u**3 * T)
    Fy = sp.expand(64 * u**2 * (4 - u**2) * T + 16 * u**2 * (T2 - 64 * u**2))
    Dg = sp.expand(32 * u * (T - 4 * u**2) ** 2)
    return F0, Fc, Fx, Fy, Dg


def poly_coeffs_u(expr, u):
    p = sp.Poly(expr, u)
    return [p.nth(k) for k in range(9)]


def to_x0_list(expr, x0, A, B, dom):
    """Convierte expr en lista [c_0, ..., c_d] de Poly(A, B) sobre GF(p)."""
    px = sp.Poly(expr, x0)
    d = px.degree()
    return [sp.Poly(px.nth(k), A, B, domain=dom) for k in range(d + 1)]


def trim_x0(plist):
    out = list(plist)
    while len(out) > 1 and out[-1].is_zero:
        out.pop()
    return out


def strip_content_x0(plist, A, B, dom):
    """Divide una lista de coeficientes Poly(A, B) por su GCD común."""
    plist = trim_x0(plist)
    g = None
    for c in plist:
        if not c.is_zero:
            g = c if g is None else sp.Poly(sp.gcd(g, c), A, B, domain=dom)
    if g is None or g.total_degree() == 0:
        return plist
    return [sp.div(c, g, domain=dom)[0] for c in plist]


def pseudo_rem_by_quad(P_list, Q_list, A, B, dom):
    """Pseudodivisión de P(x0) por la cuadrática Q(x0) = q2*x0^2 + q1*x0 + q0."""
    q0, q1, q2 = Q_list
    R = trim_x0(P_list)
    while len(R) > 2:
        lc = R.pop()
        shift = len(R) - 2
        R = [c * q2 for c in R]
        R[shift + 1] = R[shift + 1] - lc * q1
        R[shift] = R[shift] - lc * q0
        R = strip_content_x0(R, A, B, dom)
    zero_p = sp.Poly(0, A, B, domain=dom)
    b = R[0] if len(R) > 0 else zero_p
    a = R[1] if len(R) > 1 else zero_p
    return a, b  # representa a(A, B)*x0 + b(A, B) = 0


def strip_factors(poly, factor_list, dom):
    out = poly
    for fac in factor_list:
        if fac.total_degree() == 0:
            continue
        while not out.is_zero:
            q, r = sp.div(out, fac, domain=dom)
            if r.is_zero:
                out = q
            else:
                break
    return out


def minimal_poly_B_fglm(gb, A, B, p):
    """Extrae el eliminante mínimo en B y la dimensión de F_p[A, B]/gb vía Krylov."""
    lms = [sp.Poly(g, A, B, modulus=p).LM(order="grevlex") for g in gb]
    a_bounds = [i for i, j in lms if j == 0]
    b_bounds = [j for i, j in lms if i == 0]
    if not a_bounds or not b_bounds:
        return None, None

    a_max = min(a_bounds)
    b_max = min(b_bounds)
    std_monoms = [
        (i, j)
        for i in range(a_max)
        for j in range(b_max)
        if not any(i >= li and j >= lj for li, lj in lms)
    ]
    dim = len(std_monoms)
    idx_map = {m: k for k, m in enumerate(std_monoms)}

    def to_vec(expr):
        rp = sp.Poly(expr, A, B, modulus=p)
        v = [0] * dim
        for mon, coeff in rp.terms():
            v[idx_map[mon]] = int(coeff) % p
        return v

    # Eliminación incremental de 1, B, B^2, ... mod gb
    pivots = {}  # col -> (vec, b_coeffs)
    cur_expr = sp.Integer(1)
    for deg in range(dim + 1):
        vec = to_vec(cur_expr)
        b_coeffs = [0] * deg + [1]

        for col in sorted(pivots.keys()):
            if vec[col] != 0:
                fac = vec[col]
                pvec, pb = pivots[col]
                vec = [(vec[k] - fac * pvec[k]) % p for k in range(dim)]
                if len(pb) > len(b_coeffs):
                    b_coeffs += [0] * (len(pb) - len(b_coeffs))
                for k in range(len(pb)):
                    b_coeffs[k] = (b_coeffs[k] - fac * pb[k]) % p

        piv_col = next((k for k in range(dim) if vec[k] != 0), None)
        if piv_col is None:
            # Dependencia lineal encontrada: b_coeffs da el polinomio mínimo en B
            m_expr = sum((b_coeffs[k] % p) * B**k for k in range(len(b_coeffs)))
            return dim, sp.Poly(m_expr, B, modulus=p)

        inv_p = pow(vec[piv_col], p - 2, p)
        vec = [(x * inv_p) % p for x in vec]
        b_coeffs = [(x * inv_p) % p for x in b_coeffs]
        pivots[piv_col] = (vec, b_coeffs)

        _, cur_expr = gb.reduce(cur_expr * B)

    return dim, None


def main():
    t0 = time.time()
    p = 1009
    dom = sp.GF(p)
    x0, A, B, u = sp.symbols("x0 A B u")
    F0, Fc, Fx, Fy, Dg = build_blocks(x0, A, B, u)

    cF0 = poly_coeffs_u(F0, u)
    cFc = poly_coeffs_u(Fc, u)
    cFx = poly_coeffs_u(Fx, u)
    cFy = poly_coeffs_u(Fy, u)
    cDg = poly_coeffs_u(Dg, u)

    c0, x00, A0, B0, s0, y0, g0 = 7, 11, 13, 17, 19, 23, 29
    subs0 = {x0: x00, A: A0, B: B0}

    h_vals = [
        (
            int(cF0[k].subs(subs0))
            + c0 * int(cFc[k].subs(subs0))
            + s0 * int(cFx[k].subs(subs0))
            + y0 * int(cFy[k].subs(subs0))
            + g0 * int(cDg[k].subs(subs0))
        )
        % p
        for k in range(9)
    ]
    inv_lc = pow(h_vals[8], p - 2, p)
    p_monic = [(h_vals[k] * inv_lc) % p for k in range(8)]
    p0 = p_monic[0]
    print(f"Óctica P_0 mod {p}: p_0..p_7 = {p_monic}", flush=True)

    # 1. Eliminación por [u^8, u^0, u^7, u^1, u^6] (denominadores mínimos: A y A(A+4))
    Dc = p0 * A**3 + 4 * B**3
    c_num = -4 * p0 * A**2
    lam_num = 32 * A**2 * B**3
    R = [sp.expand(Dc * cF0[k] + c_num * cFc[k] - lam_num * p_monic[k]) for k in range(8)]

    S_expr = sp.cancel(-R[7] / (4 * A**2))
    G_expr = sp.cancel((16 * B**2 * S_expr - R[1]) / (32 * B**2))
    Y_expr = sp.cancel(-(cFx[6] * S_expr + R[6]) / (16 * A * (A + 4)))

    triv_AB = [sp.Poly(f, A, B, domain=dom) for f in [A, B, A + 4, Dc]]
    eqs_x0 = {}
    print("\nEcuaciones tras eliminación [u^7, u^1, u^6]:", flush=True)
    for k in [2, 3, 5, 4]:
        raw = sp.cancel(cFx[k] * S_expr + cFy[k] * Y_expr + cDg[k] * G_expr + R[k])
        num, _ = sp.fraction(raw)
        plist = strip_content_x0(to_x0_list(num, x0, A, B, dom), A, B, dom)
        assert int(sum(c.eval((A0, B0)) * pow(x00, i, p) for i, c in enumerate(plist))) % p == 0
        eqs_x0[k] = plist
        max_ab = max(c.total_degree() for c in plist if not c.is_zero)
        print(
            f"  E_{k}: deg_x0 = {len(plist) - 1}, max_deg_(A,B) = {max_ab}",
            flush=True,
        )

    # 2. Eliminar x0 usando que E_2 es cuadrática en x0
    Q = eqs_x0[2]
    assert len(Q) == 3, f"Se esperaba E_2 cuadrática en x0, se obtuvo grado {len(Q) - 1}"
    q0, q1, q2 = Q
    assert int(q2.eval((A0, B0))) % p != 0, "q2(A0, B0) = 0"

    lin = {}
    for k in [3, 5, 4]:
        ak, bk = pseudo_rem_by_quad(eqs_x0[k], Q, A, B, dom)
        assert (int(ak.eval((A0, B0))) * x00 + int(bk.eval((A0, B0)))) % p == 0
        lin[k] = (ak, bk)
        print(
            f"  L_{k} = a_{k}*x0 + b_{k}: deg(a_{k})={ak.total_degree()}, deg(b_{k})={bk.total_degree()}",
            flush=True,
        )

    a3, b3 = lin[3]
    a5, b5 = lin[5]
    a4, b4 = lin[4]
    assert int(a3.eval((A0, B0))) % p != 0, "a3(A0, B0) = 0"

    # 3. Sistema bivariado en (A, B) y limpieza de factores espurios
    C1 = a3 * b5 - a5 * b3
    C2 = a3 * b4 - a4 * b3
    C3 = q2 * b3 * b3 - q1 * a3 * b3 + q0 * a3 * a3

    extra_triv = triv_AB + [q2, a3]
    C_list = [strip_factors(c, extra_triv, dom) for c in (C1, C2, C3)]
    g_common = sp.Poly(sp.gcd(C_list[0], sp.gcd(C_list[1], C_list[2])), A, B, domain=dom)
    print(
        f"\nGCD común de (C1, C2, C3): deg = {g_common.total_degree()}, "
        f"eval(A0, B0) = {int(g_common.eval((A0, B0))) % p}",
        flush=True,
    )
    if g_common.total_degree() > 0 and int(g_common.eval((A0, B0))) % p != 0:
        C_list = [sp.div(c, g_common, domain=dom)[0] for c in C_list]

    for idx, c in enumerate(C_list, 1):
        assert int(c.eval((A0, B0))) % p == 0, f"C_{idx}(A0, B0) != 0"
        print(f"  C_{idx} limpio: deg_total = {c.total_degree()}, degs = ({c.degree(A)}, {c.degree(B)})", flush=True)

    # 4. Gröbner grevlex en 2 variables (A, B) + Krylov/FGLM para eliminante en B
    print(f"\nCalculando Gröbner grevlex en (A, B) mod {p} (t = {time.time() - t0:.2f}s)...", flush=True)
    gb = sp.groebner([c.as_expr() for c in C_list], A, B, modulus=p, order="grevlex")
    lms = [sp.Poly(g, A, B, modulus=p).LM(order="grevlex") for g in gb]
    print(f"Gröbner grevlex listo en {time.time() - t0:.2f}s! Generadores={len(gb)}, LMs={lms}", flush=True)

    dim, min_B = minimal_poly_B_fglm(gb, A, B, p)
    if dim is None:
        print("El ideal todavía tiene componente 1D en (A, B)!")
    else:
        print(f"\nDimensión algebraica total de la fibra (sobre F_p bar): {dim}")
        print(f"Grado del eliminante mínimo m(B): {min_B.degree()}")
        _, facs = sp.factor_list(min_B.as_expr(), modulus=p)
        print("Factorización de m(B) mod p:")
        for fac, mult in facs:
            fp = sp.Poly(fac, B, modulus=p)
            mark = "  <-- contiene B0" if int(fp.eval(B0)) % p == 0 else ""
            print(f"  - grado {fp.degree():2d} (mult {mult}): {fac}{mark}")


if __name__ == "__main__":
    main()
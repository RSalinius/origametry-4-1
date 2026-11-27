"""
Eliminación cerrada de los 4 parámetros lineales (c, s_xg, y1t, g1t) en el Caso 7
y cálculo exacto del grado de la fibra inversa Phi^{-1}(Phi(theta_0)) sobre F_p
usando el sistema reducido de solo 3 variables (x0, A, B).
"""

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
    Fg_sub_Fx = sp.expand(32 * u * (T - 4 * u**2) ** 2)
    return F0, Fc, Fx, Fy, Fg_sub_Fx


def poly_coeffs_u(expr, u):
    p = sp.Poly(expr, u)
    return [p.nth(k) for k in range(9)]


def main():
    p = 1009
    x0, A, B, u = sp.symbols("x0 A B u")
    F0, Fc, Fx, Fy, Dg = build_blocks(x0, A, B, u)

    cF0 = poly_coeffs_u(F0, u)
    cFc = poly_coeffs_u(Fc, u)
    cFx = poly_coeffs_u(Fx, u)
    cFy = poly_coeffs_u(Fy, u)
    cDg = poly_coeffs_u(Dg, u)

    # Punto genérico theta_0 = (c, x0, A, B, s_xg, y1t, g1t) mod p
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
    print(f"Óctica objetivo P_0 = Phi(theta_0) mod {p}:")
    print(f"  p_0..p_7 = {p_monic}")

    # Eliminación exacta de c y lambda desde [u^8] y [u^0] multiplicando por D_c = p0*A^3 + 4*B^3
    Dc = p0 * A**3 + 4 * B**3
    c_num = -4 * p0 * A**2
    lam_num = 32 * A**2 * B**3

    R = [sp.expand(Dc * cF0[k] + c_num * cFc[k] - lam_num * p_monic[k]) for k in range(8)]

    # Eliminación triangular exacta de (S, Y, G) = D_c * (s_xg, y1t, g1t) desde [u^7, u^6, u^5]
    # [u^7]: 4*A^2 * S + R[7] = 0
    S_expr = sp.cancel(-R[7] / (4 * A**2))
    # [u^6]: 16*A*(A+4) * Y + cFx[6]*S + R[6] = 0
    Y_expr = sp.cancel(-(cFx[6] * S_expr + R[6]) / (16 * A * (A + 4)))
    # [u^5]: 32*(A+4)^2 * G + cFx[5]*S + cFy[5]*Y + R[5] = 0
    G_expr = sp.cancel(-(cFx[5] * S_expr + cFy[5] * Y_expr + R[5]) / (32 * (A + 4) ** 2))

    # 4 ecuaciones restantes en (x0, A, B): [u^4], [u^3], [u^2], [u^1]
    eqs = []
    print("\nEcuaciones reducidas en (x0, A, B) tras eliminar los 4 parámetros lineales:")
    for k in [4, 3, 2, 1]:
        raw = sp.cancel(cFx[k] * S_expr + cFy[k] * Y_expr + cDg[k] * G_expr + R[k])
        num, den = sp.fraction(raw)
        poly_k = sp.Poly(num, x0, A, B, modulus=p)
        # Quitar factores triviales de A, B, A+4 si aparecen
        for triv in [A, B, A + 4]:
            pt = sp.Poly(triv, x0, A, B, modulus=p)
            while True:
                q, r = sp.div(poly_k, pt, domain=sp.GF(p))
                if r.is_zero:
                    poly_k = q
                else:
                    break
        assert int(poly_k.as_expr().subs(subs0)) % p == 0, f"Fallo en eq_{k}"
        eqs.append(poly_k.as_expr())
        print(
            f"  E_{k}: deg_total={poly_k.total_degree():2d}, "
            f"degs(x0, A, B)=({poly_k.degree(x0)}, {poly_k.degree(A)}, {poly_k.degree(B)}), "
            f"términos={len(poly_k.terms())}"
        )

    # Chequeo de rango del Jacobiano 4x3 en theta_0
    jac = sp.Matrix([[sp.diff(e, v).subs(subs0) % p for v in (x0, A, B)] for e in eqs])
    print(f"\nRango del Jacobiano 4x3 en theta_0 (debe ser 3 si la fibra es 0D): {jac.rank()}")

    # Base de Gröbner sobre F_p para hallar la dimensión y el grado exacto de la fibra
    print("\nCalculando base de Gröbner (lex) sobre F_p...")
    gb = sp.groebner(eqs, x0, A, B, modulus=p, order="lex")
    print(f"Número de generadores de la base de Gröbner: {len(gb)}")
    for idx, g in enumerate(gb):
        gp = sp.Poly(g, x0, A, B, modulus=p)
        print(f"  g_{idx + 1}: deg_total={gp.total_degree()}, LM={gp.LM()}")

    # Factorizar el polinomio univariado final en B (si la base es 0D)
    last_poly = sp.Poly(gb[-1], x0, A, B, modulus=p)
    if last_poly.degree(x0) == 0 and last_poly.degree(A) == 0:
        b_poly = sp.Poly(gb[-1], B, modulus=p)
        print(f"\nPolinomio eliminante en B: grado total = {b_poly.degree()}")
        _, facs = sp.factor_list(b_poly.as_expr(), modulus=p)
        for fac, mult in facs:
            fp = sp.Poly(fac, B, modulus=p)
            print(f"  - factor grado {fp.degree()} (mult {mult}): {fac}")
    else:
        print("\nLa fibra contiene componente positiva (degeneración en A=0, A=-4 o B=0).")


if __name__ == "__main__":
    main()
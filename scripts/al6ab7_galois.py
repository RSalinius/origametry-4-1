"""
Extracción simbólica de los polinomios de AL6ab7aa y AL6ab7ab
y certificación de sus grupos de Galois vía Dedekind + teorema de Jordan.
"""

import warnings
import sympy as sp

warnings.filterwarnings("ignore")


def denom(t):
    return t**2 + 4


def ref_point_local(x, y, t):
    """Imagen homogénea (X, Y, Z) de (x, y) bajo el pliegue a(t) de P=(0,1) -> y=-1."""
    d = denom(t)
    x_num = (4 - t**2) * x + 4 * t * y + t**3
    y_num = 4 * t * x + (t**2 - 4) * y - 2 * t**2
    return x_num, y_num, d


def ref_line_local(alpha, beta, gamma, t):
    """Imagen dual [U : V : W] de alpha*x + beta*y + gamma = 0 bajo a(t)."""
    u = -alpha * t**2 + 4 * beta * t + 4 * alpha
    v = beta * t**2 + 4 * alpha * t - 4 * beta
    w = alpha * t**3 + (gamma - 2 * beta) * t**2 + 4 * gamma
    return u, v, w


def ref_point_frame2_to_global(x2, y2, u, rot, shift):
    """Refleja (x2, y2) en el marco 2 respecto a b(u) y lo lleva a coords globales."""
    c, s = rot
    x0, y0 = shift
    r2 = c**2 + s**2
    xb, yb, db = ref_point_local(x2, y2, u)
    xg = r2 * x0 * db + c * xb - s * yb
    yg = r2 * y0 * db + s * xb + c * yb
    zg = r2 * db
    return xg, yg, zg


def ref_line_frame2_to_global(alpha2, beta2, gamma2, u, rot, shift):
    """Refleja la recta local 2 respecto a b(u) y la lleva a dual global."""
    c, s = rot
    x0, y0 = shift
    ub, vb, wb = ref_line_local(alpha2, beta2, gamma2, u)
    ug = c * ub - s * vb
    vg = s * ub + c * vb
    wg = wb - ug * x0 - vg * y0
    return ug, vg, wg


def incidence(pt_hom, line_dual):
    """Condición de incidencia punto en recta: U*X + V*Y + W*Z = 0."""
    return sp.expand(
        line_dual[0] * pt_hom[0]
        + line_dual[1] * pt_hom[1]
        + line_dual[2] * pt_hom[2]
    )


def cycle_type_mod_p(poly, p):
    t = poly.gen
    if int(poly.LC()) % p == 0:
        return None
    poly_p = sp.Poly(poly.as_expr(), t, modulus=p)
    if sp.gcd(poly_p, poly_p.diff()).degree() > 0:
        return None
    _, factors = sp.factor_list(poly.as_expr(), modulus=p)
    degrees = []
    for fac, mult in factors:
        deg = sp.Poly(fac, t, modulus=p).degree()
        degrees.extend([deg] * mult)
    return tuple(sorted(degrees))


def has_transposition_power(ct):
    return [d for d in ct if d % 2 == 0] == [2]


def analyze_resultant(name, eq1, eq2, t, u, max_prime=500):
    print("=" * 70)
    print(f"AXIOMA: {name}")
    res = sp.resultant(eq1, eq2, u)
    _, factors = sp.factor_list(res, t)
    print("Factores irreducibles sobre Q del resultante en t:")
    main_poly = None
    for fac, mult in factors:
        p_fac = sp.Poly(fac, t, domain="ZZ")
        deg = p_fac.degree()
        print(f"  - grado {deg} (mult {mult})")
        if main_poly is None or deg > main_poly.degree():
            main_poly = p_fac

    d = main_poly.degree()
    print(f"\nFactor principal: grado d = {d}")
    certs = {"d-cycle": None, "(d-1)-cycle": None, "transposition": None}
    seen_types = set()

    for p in sp.primerange(3, max_prime):
        ct = cycle_type_mod_p(main_poly, p)
        if ct is None:
            continue
        seen_types.add(ct)
        if certs["d-cycle"] is None and ct == (d,):
            certs["d-cycle"] = (p, ct)
        if certs["(d-1)-cycle"] is None and ct == (1, d - 1):
            certs["(d-1)-cycle"] = (p, ct)
        if certs["transposition"] is None and has_transposition_power(ct):
            certs["transposition"] = (p, ct)
        if all(certs.values()):
            break

    print(f"Certificados de Dedekind para S_{d}:")
    for k, v in certs.items():
        print(f"  - {k:14s}: {v}")
    if all(certs.values()):
        print(f"==> CERTIFICADO: Gal(f) = S_{d} (por Dedekind + teorema de Jordan)")
    else:
        print(f"Tipos de ciclo observados (muestra): {sorted(seen_types)[:12]}")


def main():
    t, u = sp.symbols("t u")
    rot = (1, 2)
    shift = (1, 3)

    # Condición 1 común: Ref_a(Q1) in Ref_b(M1)
    eq1 = incidence(
        ref_point_local(2, -1, t),
        ref_line_frame2_to_global(1, 2, -1, u, rot, shift),
    )

    # Caso A: AL6ab7aa -> Ref_a(Q2) in Ref_b(M2)
    eq2_aa = incidence(
        ref_point_local(-1, 3, t),
        ref_line_frame2_to_global(2, -1, 3, u, rot, shift),
    )
    analyze_resultant("AL6ab7aa", eq1, eq2_aa, t, u)

    # Caso B: AL6ab7ab -> Ref_b(Q2) in Ref_a(M2)
    eq2_ab = incidence(
        ref_point_frame2_to_global(1, -2, u, rot, shift),
        ref_line_local(1, 1, -2, t),
    )
    analyze_resultant("AL6ab7ab", eq1, eq2_ab, t, u)


if __name__ == "__main__":
    main()
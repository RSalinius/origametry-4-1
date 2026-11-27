"""
Barrido de especializaciones geométricas de la forma canónica de AL6ab7aa
(M1: x + g1 = 0, M2: y + g2 = 0 -> Sylvester 5x5, 10 parámetros esenciales).
Busca familias limpias de grado d in {8, 9, 10} con Gal(f) = S_d.
"""

import warnings
import sympy as sp

warnings.filterwarnings("ignore")

t, u = sp.symbols("t u")


def ref_point(x, y):
    return (4 - t**2) * x + 4 * t * y + t**3, 4 * t * x + (t**2 - 4) * y - 2 * t**2, t**2 + 4


def ref_line_f2(a, b, g, c, s, x0, y0):
    ub = a * (4 - u**2) + 4 * b * u
    vb = b * (u**2 - 4) + 4 * a * u
    wb = a * u**3 + (g - 2 * b) * u**2 + 4 * g
    ug = c * ub - s * vb
    vg = s * ub + c * vb
    wg = wb - ug * x0 - vg * y0
    return ug, vg, wg


def inc(x, y, a, b, g, c, s, x0, y0):
    rx, ry, rz = ref_point(x, y)
    ug, vg, wg = ref_line_f2(a, b, g, c, s, x0, y0)
    return sp.expand(ug * rx + vg * ry + wg * rz)


def cycle_type_mod_p(poly, p):
    if int(poly.LC()) % p == 0:
        return None
    poly_p = sp.Poly(poly.as_expr(), t, modulus=p)
    if sp.gcd(poly_p, poly_p.diff()).degree() > 0:
        return None
    _, factors = sp.factor_list(poly.as_expr(), modulus=p)
    degs = []
    for fac, mult in factors:
        degs.extend([sp.Poly(fac, t, modulus=p).degree()] * mult)
    return tuple(sorted(degs))


def test_case(name, cfg):
    c, s, x0, y0, x1, y1, g1, x2, y2, g2 = cfg
    eq1 = inc(x1, y1, 1, 0, g1, c, s, x0, y0)
    eq2 = inc(x2, y2, 0, 1, g2, c, s, x0, y0)
    res = sp.resultant(eq1, eq2, u)
    _, factors = sp.factor_list(res, t)
    degs = [(sp.Poly(f, t, domain="ZZ").degree(), m) for f, m in factors]
    main_poly = max((sp.Poly(f, t, domain="ZZ") for f, _ in factors), key=lambda p: p.degree())
    d = main_poly.degree()

    certs = {"d": None, "d-1": None, "swap": None}
    for p in sp.primerange(3, 400):
        ct = cycle_type_mod_p(main_poly, p)
        if ct is None:
            continue
        if certs["d"] is None and ct == (d,):
            certs["d"] = p
        if certs["d-1"] is None and ct == (1, d - 1):
            certs["d-1"] = p
        if certs["swap"] is None and [k for k in ct if k % 2 == 0] == [2]:
            certs["swap"] = (p, ct)
        if all(certs.values()):
            break

    status = f"S_{d} CERTIFICADO" if all(certs.values()) else f"incompleto {certs}"
    print(f"{name:38s} | factores={str(degs):26s} | d={d:2d} | {status}")


def main():
    # (c, s, x0, y0, x1, y1, g1, x2, y2, g2)
    base = (3, 5, 7, 11, 2, -3, 13, -5, 17, -19)
    cases = [
        ("1. Canónica general (10 params)", base),
        ("2. Q1 = P1 = (0, 1) [eq1 lineal en t]", (3, 5, 7, 11, 0, 1, 13, -5, 17, -19)),
        ("3. Q2 = P1 = (0, 1) [eq2 lineal en t]", (3, 5, 7, 11, 2, -3, 13, 0, 1, -19)),
        ("4. Q1 = Q2 (colapso a AL6ab8?)", (3, 5, 7, 11, 2, -3, 13, 2, -3, -19)),
        ("5. Q1 = (0, 1) y s = 0 (L1 || L2)", (1, 0, 7, 11, 0, 1, 13, -5, 17, -19)),
        ("6. Q1 = (0, 1) y c = 0 (L1 _|_ L2)", (0, 1, 7, 11, 0, 1, 13, -5, 17, -19)),
        ("7. Q2 = (0, 1) y s = 0 (L1 || L2)", (1, 0, 7, 11, 2, -3, 13, 0, 1, -19)),
        ("8. Q2 = (0, 1) y c = 0 (L1 _|_ L2)", (0, 1, 7, 11, 2, -3, 13, 0, 1, -19)),
        ("9. Q1 = (0, 1) y y2 = -1 (Q2 en L1)", (3, 5, 7, 11, 0, 1, 13, -5, -1, -19)),
        ("10. Q1=(0,1), M1 por P2 (g1=0)", (3, 5, 7, 11, 0, 1, 0, -5, 17, -19)),
        ("11. Q1=(0,1), M2 por P2 (g2=-1)", (3, 5, 7, 11, 0, 1, 13, -5, 17, -1)),
        ("12. Q1=(0,1), raíz t=0,u=0 (g1,g2)", (3, 5, 7, 11, 0, 1, 7 * 3 - 11 * 5 + 5, -5, 17, -19)),
    ]
    for name, cfg in cases:
        test_case(name, cfg)


if __name__ == "__main__":
    main()
"""
Barrido sistemático de los axiomas de 2 pliegues de alta complejidad
(AL6ab5a5b, AL6ab5a7a, AL6ab5a7b, AL6ab7ab y sus especializaciones racionales
con Q_i = P_i) para identificar candidatos de grado >= 8 con baja dimensión no lineal.
"""

import warnings
import sympy as sp

warnings.filterwarnings("ignore")

t, u = sp.symbols("t u")


def ref_point_local(x, y, var):
    return (
        (4 - var**2) * x + 4 * var * y + var**3,
        4 * var * x + (var**2 - 4) * y - 2 * var**2,
        var**2 + 4,
    )


def ref_line_local(a, b, g, var):
    return (
        a * (4 - var**2) + 4 * b * var,
        b * (var**2 - 4) + 4 * a * var,
        a * var**3 + (g - 2 * b) * var**2 + 4 * g,
    )


def crease_local(var):
    """Pliegue a(var) : 2*var*x - 4*y - var^2 = 0."""
    return 2 * var, -4, -(var**2)


def line_f2_to_global(ub, vb, wb, c, s, x0, y0):
    ug = c * ub - s * vb
    vg = s * ub + c * vb
    wg = wb - ug * x0 - vg * y0
    return ug, vg, wg


def point_f2_to_global(x2, y2, var, c, s, x0, y0):
    r2 = c**2 + s**2
    xb, yb, db = ref_point_local(x2, y2, var)
    return r2 * x0 * db + c * xb - s * yb, r2 * y0 * db + s * xb + c * yb, r2 * db


def inc(pt, ln):
    return sp.expand(ln[0] * pt[0] + ln[1] * pt[1] + ln[2] * pt[2])


def eq_AL5a(qx, qy, c, s, x0, y0):
    """Ref_a(Q) en el pliegue b(u)."""
    pt = ref_point_local(qx, qy, t)
    ln = line_f2_to_global(*crease_local(u), c, s, x0, y0)
    return inc(pt, ln)


def eq_AL5b(q2x, q2y, c, s, x0, y0):
    """Ref_b(Q2) en el pliegue a(t)."""
    pt = point_f2_to_global(q2x, q2y, u, c, s, x0, y0)
    ln = crease_local(t)
    return inc(pt, ln)


def eq_AL7a(qx, qy, a, b, g, c, s, x0, y0):
    """Ref_a(Q) en Ref_b(M)."""
    pt = ref_point_local(qx, qy, t)
    ln = line_f2_to_global(*ref_line_local(a, b, g, u), c, s, x0, y0)
    return inc(pt, ln)


def eq_AL7b(q2x, q2y, a, b, g, c, s, x0, y0):
    """Ref_b(Q2) en Ref_a(M)."""
    pt = point_f2_to_global(q2x, q2y, u, c, s, x0, y0)
    ln = ref_line_local(a, b, g, t)
    return inc(pt, ln)


def cycle_type_mod_p(poly, p):
    if int(poly.LC()) % p == 0:
        return None
    pp = sp.Poly(poly.as_expr(), poly.gen, modulus=p)
    if sp.gcd(pp, pp.diff()).degree() > 0:
        return None
    _, facs = sp.factor_list(poly.as_expr(), modulus=p)
    degs = []
    for f, m in facs:
        degs.extend([sp.Poly(f, poly.gen, modulus=p).degree()] * m)
    return tuple(sorted(degs))


def check_axiom(name, eq1, eq2, elim_var=u, keep_var=t):
    res = sp.resultant(eq1, eq2, elim_var)
    _, facs = sp.factor_list(res, keep_var)
    degs = [(sp.Poly(f, keep_var, domain="ZZ").degree(), m) for f, m in facs]
    main_poly = max((sp.Poly(f, keep_var, domain="ZZ") for f, _ in facs), key=lambda p: p.degree())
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
            certs["swap"] = p
        if all(certs.values()):
            break

    gal = f"S_{d} CERT" if all(certs.values()) else f"incomp {certs}"
    print(f"{name:40s} | d={d:2d} | {gal:14s} | facs={degs}")


def main():
    c, s, x0, y0 = 3, 5, 7, 11
    cases = [
        # AL6ab5a5b
        (
            "AL6ab5a5b general (8 params)",
            eq_AL5a(2, -3, c, s, x0, y0),
            eq_AL5b(-5, 2, c, s, x0, y0),
        ),
        (
            "AL6ab5a5b con Q1=P1=(0,1)",
            eq_AL5a(0, 1, c, s, x0, y0),
            eq_AL5b(-5, 2, c, s, x0, y0),
        ),
        # AL6ab5a7a
        (
            "AL6ab5a7a general (10 params)",
            eq_AL5a(2, -3, c, s, x0, y0),
            eq_AL7a(-5, 2, 1, 2, -13, c, s, x0, y0),
        ),
        (
            "AL6ab5a7a con Q1=P1=(0,1)",
            eq_AL5a(0, 1, c, s, x0, y0),
            eq_AL7a(-5, 2, 1, 2, -13, c, s, x0, y0),
        ),
        (
            "AL6ab5a7a con Q1=(0,1) y s=0",
            eq_AL5a(0, 1, c, 0, x0, y0),
            eq_AL7a(-5, 2, 1, 2, -13, c, 0, x0, y0),
        ),
        (
            "AL6ab5a7a con Q1=(0,1), s=0, a=0",
            eq_AL5a(0, 1, c, 0, x0, y0),
            eq_AL7a(-5, 2, 0, 1, -13, c, 0, x0, y0),
        ),
        # AL6ab5a7b
        (
            "AL6ab5a7b general (10 params)",
            eq_AL5a(2, -3, c, s, x0, y0),
            eq_AL7b(-5, 2, 1, 2, -13, c, s, x0, y0),
        ),
        (
            "AL6ab5a7b con Q1=P1=(0,1)",
            eq_AL5a(0, 1, c, s, x0, y0),
            eq_AL7b(-5, 2, 1, 2, -13, c, s, x0, y0),
        ),
        (
            "AL6ab5a7b con Q1=(0,1) y s=0",
            eq_AL5a(0, 1, c, 0, x0, y0),
            eq_AL7b(-5, 2, 1, 2, -13, c, 0, x0, y0),
        ),
        # AL6ab7ab con especializaciones racionales
        (
            "AL6ab7ab con Q1=P1=(0,1)",
            eq_AL7a(0, 1, 1, 2, -13, c, s, x0, y0),
            eq_AL7b(-5, 2, 2, -1, 7, c, s, x0, y0),
        ),
        (
            "AL6ab7ab con Q1=P1=(0,1) y Q2=P2=(0,1)",
            eq_AL7a(0, 1, 1, 2, -13, c, s, x0, y0),
            eq_AL7b(0, 1, 2, -1, 7, c, s, x0, y0),
        ),
        (
            "AL6ab7ab con Q1=P1, Q2=P2, s=0",
            eq_AL7a(0, 1, 1, 2, -13, c, 0, x0, y0),
            eq_AL7b(0, 1, 2, -1, 7, c, 0, x0, y0),
        ),
    ]
    for name, e1, e2 in cases:
        check_axiom(name, e1, e2)


if __name__ == "__main__":
    main()
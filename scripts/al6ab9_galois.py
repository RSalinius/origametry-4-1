"""
Extracción simbólica del polinomio de grado 8 de AL6ab9
y búsqueda de certificados de Dedekind para Gal(f_0) = S_8.
"""

import math
import sympy as sp


def dual_param(alpha, beta, gamma, t):
    """Parametrización dual [U(t) : V(t) : W(t)] de Ref_{a(t)}(M_1)."""
    u = -alpha * t**2 + 4 * beta * t + 4 * alpha
    v = beta * t**2 + 4 * alpha * t - 4 * beta
    w = alpha * t**3 + (gamma - 2 * beta) * t**2 + 4 * gamma
    return u, v, w


def dual_cubic(alpha, beta, gamma, u, v, w):
    """Cúbica dual implícita C* (idéntica a DualCubicAL6ab9.lean)."""
    norm_sq = alpha**2 + beta**2
    form_p = alpha * u - beta * v
    form_q = beta * u + alpha * v
    form_l = norm_sq * w - alpha * form_q - gamma * form_p
    form_m = (gamma - beta) * form_q - 2 * alpha * form_p
    return form_q * (form_l**2 - form_m**2) + 2 * form_p * form_m * form_l


def build_al6ab9_poly(
    m1=(1, 0, 1),
    m2=(1, 1, 2),
    rot=(1, 2),
    shift=(1, 3),
):
    """Construye el polinomio primitivo f_0(t) in Z[t] de AL6ab9."""
    t = sp.Symbol("t")
    a1, b1, g1 = m1
    a2, b2, g2 = m2
    c, s = rot
    x0, y0 = shift
    r_sq = c**2 + s**2

    u1, v1, w1 = dual_param(a1, b1, g1, t)
    u2 = c * u1 + s * v1
    v2 = -s * u1 + c * v1
    w2 = r_sq * (u1 * x0 + v1 * y0 + w1)

    expr = sp.expand(dual_cubic(a2, b2, g2, u2, v2, w2))
    poly = sp.Poly(expr, t, domain="ZZ")
    _, prim = poly.primitive()
    return prim


def cycle_type_mod_p(poly, p):
    """Retorna la tupla ordenada de grados de factores irreducibles mod p."""
    t = poly.gen
    lc = int(poly.LC())
    if lc % p == 0:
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


def has_transposition_power(cycle_type):
    """True si existe una potencia del elemento que es una 2-ciclo (trasposición)."""
    evens = [d for d in cycle_type if d % 2 == 0]
    return evens == [2]


def search_dedekind_certificates(poly, max_prime=500):
    """
    Busca tres primos que certifican Gal(poly) = S_8:
      - p_irred: tipo (8,)        -> 8-ciclo (irreducible => transitivo)
      - p_7cyc:  tipo (1, 7)      -> 7-ciclo (2-transitivo => primitivo)
      - p_trans: exactamente un 2 y el resto impares -> potencia = trasposición
    Por el teorema de Jordan, un subgrupo primitivo de S_n con una trasposición es S_n.
    """
    certs = {"8-cycle": None, "7-cycle": None, "transposition": None}
    for p in sp.primerange(3, max_prime):
        ct = cycle_type_mod_p(poly, p)
        if ct is None:
            continue
        if certs["8-cycle"] is None and ct == (8,):
            certs["8-cycle"] = (p, ct)
        if certs["7-cycle"] is None and ct == (1, 7):
            certs["7-cycle"] = (p, ct)
        if certs["transposition"] is None and has_transposition_power(ct):
            certs["transposition"] = (p, ct)
        if all(certs.values()):
            break
    return certs


def main():
    poly = build_al6ab9_poly()
    print(f"Grado de f_0(t): {poly.degree()}")
    print(f"f_0(t) = {poly.as_expr()}")
    print(f"Coeficientes (mayor a menor grado): {poly.all_coeffs()}")
    print(f"Irreducible sobre Q: {poly.is_irreducible}")

    certs = search_dedekind_certificates(poly)
    print("\nCertificados de Dedekind encontrados:")
    for key, val in certs.items():
        if val is None:
            print(f"  - {key}: NO encontrado")
        else:
            p, ct = val
            _, factors = sp.factor_list(poly.as_expr(), modulus=p)
            fac_str = " * ".join(f"({f})" for f, _ in factors)
            print(f"  - {key}: p = {p}, tipo = {ct}")
            print(f"      mod {p}: {fac_str}")


if __name__ == "__main__":
    main()
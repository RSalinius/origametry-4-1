"""
Clasifica en pocos segundos (sin bases de Gröbner) cada factor de m(B) mod 1009
como GENUINO (punto real de la fibra Phi^{-1}(P_0)) o ESPURIO (denominador nulo
A(A+4)B*Dc*q2 = 0 o lugar falso a3 = b3 = 0), trabajando exactamente en
K[A] con K = F_1009[B] / <f(B)>.
"""

import time
import sympy as sp
from octic_inverse_fiber import build_blocks, poly_coeffs_u

P = 1009

# Factores irreducibles exactos de m(B) mod 1009 obtenidos en octic_inverse_fiber.py
# Formato: (etiqueta, lista de coeficientes [c_0, c_1, ..., c_d])
FACTORS_B = [
    ("deg 1 (B - 17, contiene B0)", [-17, 1]),
    ("deg 1 (B - 251)", [-251, 1]),
    ("deg 1 (B - 16, mult 6)", [-16, 1]),
    ("deg 1 (B, mult 26)", [0, 1]),
    ("deg 3", [-255, -297, 75, 1]),
    ("deg 4", [305, -2, 319, -20, 1]),
    ("deg 7", [-166, -78, 98, -329, -78, -499, -96, 1]),
    (
        "deg 39",
        [
            -302, -72, 392, -328, -473, 111, 292, 17, 298, 320,
            249, 450, 118, -436, -133, 26, -130, 140, -198, -40,
            217, 156, -84, -299, -278, 8, 504, 326, 264, -463,
            286, 474, -201, 55, -107, -367, -224, -128, 10, 1,
        ],
    ),
]


# --- Aritmética en F_p[B] y K = F_p[B]/<f(B)> ---
def fp_trim(a):
    out = [x % P for x in a]
    while out and out[-1] == 0:
        out.pop()
    return out


def fp_add(a, b):
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % P for i in range(n)]
    return fp_trim(res)


def fp_sub(a, b):
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % P for i in range(n)]
    return fp_trim(res)


def fp_mul(a, b):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % P
    return fp_trim(res)


def fp_divmod(a, b):
    r = fp_trim(a)
    b = fp_trim(b)
    db = len(b) - 1
    inv_lc = pow(b[-1], P - 2, P)
    if len(r) < len(b):
        return [], r
    q = [0] * (len(r) - db)
    for i in range(len(r) - 1, db - 1, -1):
        if r[i]:
            fac = (r[i] * inv_lc) % P
            q[i - db] = fac
            for j in range(db + 1):
                r[i - db + j] = (r[i - db + j] - fac * b[j]) % P
    return fp_trim(q), fp_trim(r)


def k_mul(a, b, mod_f):
    if not a or not b:
        return []
    return fp_divmod(fp_mul(a, b), mod_f)[1]


def k_inv(a, mod_f):
    r0, r1 = fp_trim(a), fp_trim(mod_f)
    s0, s1 = [1], []
    while r1:
        q, r2 = fp_divmod(r0, r1)
        r0, r1 = r1, r2
        s0, s1 = s1, fp_sub(s0, fp_mul(q, s1))
    assert len(r0) == 1, "Elemento no invertible en K (f no irreducible o divisor de cero)"
    inv_c = pow(r0[0], P - 2, P)
    return fp_divmod([(x * inv_c) % P for x in s0], mod_f)[1]


# --- Aritmética univariada en K[A] ---
def ka_trim(a):
    out = list(a)
    while out and not out[-1]:
        out.pop()
    return out


def ka_add(a, b):
    n = max(len(a), len(b))
    res = [fp_add(a[i] if i < len(a) else [], b[i] if i < len(b) else []) for i in range(n)]
    return ka_trim(res)


def ka_sub(a, b):
    n = max(len(a), len(b))
    res = [fp_sub(a[i] if i < len(a) else [], b[i] if i < len(b) else []) for i in range(n)]
    return ka_trim(res)


def ka_mul(a, b, mod_f):
    if not a or not b:
        return []
    res = [[] for _ in range(len(a) + len(b) - 1)]
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    res[i + j] = fp_add(res[i + j], k_mul(ai, bj, mod_f))
    return ka_trim(res)


def ka_divmod(a, b, mod_f):
    r = ka_trim(a)
    b = ka_trim(b)
    assert b, "División por cero en K[A]"
    db = len(b) - 1
    inv_lc = k_inv(b[-1], mod_f)
    if len(r) < len(b):
        return [], r
    q = [[] for _ in range(len(r) - db)]
    for i in range(len(r) - 1, db - 1, -1):
        if r[i]:
            fac = k_mul(r[i], inv_lc, mod_f)
            q[i - db] = fac
            for j in range(db + 1):
                if b[j]:
                    r[i - db + j] = fp_sub(r[i - db + j], k_mul(fac, b[j], mod_f))
    return ka_trim(q), ka_trim(r)


def ka_gcd(a, b, mod_f):
    r0, r1 = ka_trim(a), ka_trim(b)
    while r1:
        _, r2 = ka_divmod(r0, r1, mod_f)
        r0, r1 = r1, r2
    if r0:
        inv_lc = k_inv(r0[-1], mod_f)
        r0 = [k_mul(c, inv_lc, mod_f) for c in r0]
    return ka_trim(r0)


def ka_saturate(poly, bad, mod_f):
    cur = ka_trim(poly)
    bad = ka_trim(bad)
    if not cur or not bad:
        return cur
    while True:
        g = ka_gcd(cur, bad, mod_f)
        if len(g) <= 1:
            break
        cur, _ = ka_divmod(cur, g, mod_f)
    return cur


def ka_eval(poly, a_val, mod_f):
    acc = []
    for c in reversed(poly):
        acc = fp_add(k_mul(acc, a_val, mod_f), c)
    return acc


def ka_deg(poly):
    return len(poly) - 1


def strip_content_ka(plist, mod_f):
    out = list(plist)
    while len(out) > 1 and not out[-1]:
        out.pop()
    g = []
    for c in out:
        if c:
            g = c if not g else ka_gcd(g, c, mod_f)
    if len(g) <= 1:
        return out
    return [ka_divmod(c, g, mod_f)[0] if c else [] for c in out]


def pseudo_rem_quad_ka(p_list, q_list, mod_f):
    q0, q1, q2 = q_list
    r = list(p_list)
    while len(r) > 2:
        lc = r.pop()
        shift = len(r) - 2
        r = [ka_mul(c, q2, mod_f) for c in r]
        r[shift + 1] = ka_sub(r[shift + 1], ka_mul(lc, q1, mod_f))
        r[shift] = ka_sub(r[shift], ka_mul(lc, q0, mod_f))
        r = strip_content_ka(r, mod_f)
    b = r[0] if len(r) > 0 else []
    a = r[1] if len(r) > 1 else []
    return a, b


def poly_ab_to_ka(pab, b_pows, mod_f):
    """Convierte SymPy Poly(A, B, modulus=P) a polinomio en K[A]."""
    max_a = pab.degree(0)
    if max_a < 0:
        return []
    res = [[] for _ in range(max_a + 1)]
    for (da, db), coeff in pab.terms():
        c = int(coeff) % P
        if c:
            term = fp_trim([(c * x) % P for x in b_pows[db]])
            res[da] = fp_add(res[da], term)
    return ka_trim(res)


def eval_x0_poly(plist, a_val, x0_val, mod_f):
    acc = []
    for cA in reversed(plist):
        valA = ka_eval(cA, a_val, mod_f)
        acc = fp_add(k_mul(acc, x0_val, mod_f), valA)
    return acc


def main():
    t0 = time.time()
    x0, A, B, u = sp.symbols("x0 A B u")
    F0, Fc, Fx, Fy, Dg = build_blocks(x0, A, B, u)
    cF0, cFc, cFx, cFy, cDg = (poly_coeffs_u(f, u) for f in (F0, Fc, Fx, Fy, Dg))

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
        % P
        for k in range(9)
    ]
    inv_lc = pow(h_vals[8], P - 2, P)
    p_monic = [(h_vals[k] * inv_lc) % P for k in range(8)]
    p0 = p_monic[0]

    Dc = p0 * A**3 + 4 * B**3
    R = [sp.expand(Dc * cF0[k] - 4 * p0 * A**2 * cFc[k] - 32 * A**2 * B**3 * p_monic[k])
         for k in range(8)]

    S_expr = sp.cancel(-R[7] / (4 * A**2))
    G_expr = sp.cancel((16 * B**2 * S_expr - R[1]) / (32 * B**2))
    Y_expr = sp.cancel(-(cFx[6] * S_expr + R[6]) / (16 * A * (A + 4)))

    # Guardar E_2, E_3, E_5, E_4 como listas de Poly(A, B, modulus=P) sin GCD bivariado
    eqs_raw = {}
    max_b_deg = 3
    for k in [2, 3, 5, 4]:
        raw = sp.cancel(cFx[k] * S_expr + cFy[k] * Y_expr + cDg[k] * G_expr + R[k])
        num, _ = sp.fraction(raw)
        px = sp.Poly(num, x0)
        plist = []
        for i in range(px.degree() + 1):
            pab = sp.Poly(px.nth(i), A, B, modulus=P)
            if pab.degree(1) > max_b_deg:
                max_b_deg = pab.degree(1)
            plist.append(pab)
        eqs_raw[k] = plist

    print(f"Ecuaciones E_2, E_3, E_5, E_4 listas en {time.time() - t0:.2f}s.\n")

    total_genuine = 0
    for label, f_coeffs in FACTORS_B:
        mod_f = fp_trim(f_coeffs)
        deg_B = len(mod_f) - 1

        # Precomputar B^k mod f(B)
        b_pows = [[1]]
        b_gen = fp_divmod([0, 1], mod_f)[1]
        for _ in range(max_b_deg):
            b_pows.append(k_mul(b_pows[-1], b_gen, mod_f))

        # Si B == 0 en K, es trivialmente espurio (p0 = -4c B^3 != 0)
        if not b_gen:
            print(f"[{label:28s}] ESPURIO (B = 0 anula el término constante p_0)")
            continue

        eqs_k = {
            k: strip_content_ka([poly_ab_to_ka(pab, b_pows, mod_f) for pab in plist], mod_f)
            for k, plist in eqs_raw.items()
        }
        q0, q1, q2 = eqs_k[2]
        a3, b3 = pseudo_rem_quad_ka(eqs_k[3], eqs_k[2], mod_f)
        a5, b5 = pseudo_rem_quad_ka(eqs_k[5], eqs_k[2], mod_f)
        a4, b4 = pseudo_rem_quad_ka(eqs_k[4], eqs_k[2], mod_f)

        C1 = ka_sub(ka_mul(a3, b5, mod_f), ka_mul(a5, b3, mod_f))
        C2 = ka_sub(ka_mul(a3, b4, mod_f), ka_mul(a4, b3, mod_f))
        C3 = ka_add(
            ka_sub(ka_mul(q2, ka_mul(b3, b3, mod_f), mod_f), ka_mul(q1, ka_mul(a3, b3, mod_f), mod_f)),
            ka_mul(q0, ka_mul(a3, a3, mod_f), mod_f),
        )

        g_tot = ka_gcd(C1, ka_gcd(C2, C3, mod_f), mod_f)

        # Polinomios degenerados en K[A]
        poly_A = [[], [1]]
        poly_Ap4 = [[4], [1]]
        b3_4 = fp_trim([(4 * x) % P for x in b_pows[3]])
        poly_Dc = ka_trim([b3_4, [], [], [p0 % P]])

        g_a3b3 = ka_gcd(a3, b3, mod_f)
        g_after_den = g_tot
        killed_by = []
        for dname, dpoly in [("A=0", poly_A), ("A=-4", poly_Ap4), ("Dc=0", poly_Dc), ("q2=0", q2)]:
            g_hit = ka_gcd(g_after_den, dpoly, mod_f)
            if ka_deg(g_hit) > 0:
                killed_by.append(f"{dname}(deg {ka_deg(g_hit)})")
                g_after_den = ka_saturate(g_after_den, dpoly, mod_f)

        g_hit_ab = ka_gcd(g_after_den, g_a3b3, mod_f)
        g_clean = ka_saturate(g_after_den, g_a3b3, mod_f)
        if ka_deg(g_hit_ab) > 0:
            # Comprobar si algún punto de a3=b3=0 cumple también L5 y E2
            C5_alt = ka_add(
                ka_sub(ka_mul(q2, ka_mul(b5, b5, mod_f), mod_f), ka_mul(q1, ka_mul(a5, b5, mod_f), mod_f)),
                ka_mul(q0, ka_mul(a5, a5, mod_f), mod_f),
            )
            g_ab_genuine = ka_saturate(ka_gcd(g_hit_ab, C5_alt, mod_f), ka_gcd(a5, b5, mod_f), mod_f)
            killed_by.append(f"a3=b3=0(deg {ka_deg(g_hit_ab)}, genuinos_en_el={ka_deg(g_ab_genuine)})")
            if ka_deg(g_ab_genuine) > 0:
                total_genuine += deg_B * ka_deg(g_ab_genuine)

        deg_clean = ka_deg(g_clean)
        total_genuine += deg_B * max(0, deg_clean)

        verdict = "GENUINO" if deg_clean > 0 else "ESPURIO"
        extra = ""
        if deg_clean == 1:
            # A_sol = -g_clean[0] / g_clean[1]
            a_sol = fp_sub([], k_mul(g_clean[0], k_inv(g_clean[1], mod_f), mod_f))
            x0_sol = fp_sub([], k_mul(ka_eval(b3, a_sol, mod_f), k_inv(ka_eval(a3, a_sol, mod_f), mod_f), mod_f))
            checks = [not eval_x0_poly(eqs_k[k], a_sol, x0_sol, mod_f) for k in [2, 3, 5, 4]]
            if deg_B == 1:
                a_int = a_sol[0] if a_sol else 0
                x0_int = x0_sol[0] if x0_sol else 0
                extra = f" -> A={a_int}, x0={x0_int}, E2..E5==0: {all(checks)}"
            else:
                extra = f" -> (A, x0) en F_p^{deg_B} verificados, E2..E5==0: {all(checks)}"
        print(
            f"[{label:28s}] {verdict:7s} | deg_A(tot)={ka_deg(g_tot):2d}, "
            f"deg_A(genuino)={max(0, deg_clean):2d} | filtro={killed_by}{extra}"
        )

    print(f"\n==> GRADO GENUINO TOTAL DE LA FIBRA Phi^{{-1}}(P_0): {total_genuine} (t = {time.time() - t0:.2f}s)")


if __name__ == "__main__":
    main()
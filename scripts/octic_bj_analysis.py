"""
1. Verificación rigurosa de que ningún punto genuino de Phi^{-1}(P_0) se esconde
   en el lugar q2(A, B) = 0 (cerrando la prueba numérica-exacta de deg(Phi) = 1).
2. Extracción simbólica cerrada de la parametrización de Bring-Jerrard
   (p_7 = p_6 = p_5 = 0): h_k(x0, A, B, c) = alpha_k + c * beta_k (k = 0..4).
3. Rango exacto del Jacobiano del mapa Bring-Jerrard Psi : A^4 -> A^5
   (bruto y módulo escalamiento v = sigma * u).
"""

import time
import sympy as sp
from octic_inverse_fiber import build_blocks, poly_coeffs_u
from octic_filter_fiber import (
    FACTORS_B,
    P,
    fp_divmod,
    fp_trim,
    k_mul,
    ka_add,
    ka_deg,
    ka_divmod,
    ka_gcd,
    ka_mul,
    ka_saturate,
    ka_sub,
    ka_trim,
    poly_ab_to_ka,
    strip_content_ka,
)
from al6ab7_jacobian import P as P_JAC, rank_mod_p


def check_q2_locus():
    print("=" * 74)
    print("PARTE 1: VERIFICACIÓN RIGUROSA EN EL LUGAR q2(A, B) = 0 (mod 1009)")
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
    R = [
        sp.expand(Dc * cF0[k] - 4 * p0 * A**2 * cFc[k] - 32 * A**2 * B**3 * p_monic[k])
        for k in range(8)
    ]
    S_expr = sp.cancel(-R[7] / (4 * A**2))
    G_expr = sp.cancel((16 * B**2 * S_expr - R[1]) / (32 * B**2))
    Y_expr = sp.cancel(-(cFx[6] * S_expr + R[6]) / (16 * A * (A + 4)))

    eqs_raw = {}
    max_b_deg = 3
    for k in [2, 3, 5, 4]:
        raw = sp.cancel(cFx[k] * S_expr + cFy[k] * Y_expr + cDg[k] * G_expr + R[k])
        num, _ = sp.fraction(raw)
        px = sp.Poly(num, x0)
        plist = []
        for i in range(px.degree() + 1):
            pab = sp.Poly(px.nth(i), A, B, modulus=P)
            max_b_deg = max(max_b_deg, pab.degree(1))
            plist.append(pab)
        eqs_raw[k] = plist

    hidden_total = 0
    for label, f_coeffs in FACTORS_B:
        mod_f = fp_trim(f_coeffs)
        deg_B = len(mod_f) - 1
        b_gen = fp_divmod([0, 1], mod_f)[1]
        if not b_gen:
            continue
        b_pows = [[1]]
        for _ in range(max_b_deg):
            b_pows.append(k_mul(b_pows[-1], b_gen, mod_f))

        eqs_k = {
            k: strip_content_ka([poly_ab_to_ka(pab, b_pows, mod_f) for pab in plist], mod_f)
            for k, plist in eqs_raw.items()
        }
        q0, q1, q2 = eqs_k[2]
        # Sobre q2 = 0, E_2 se reduce a q1*x0 + q0 = 0.
        # Sustituimos homogéneamente x0 = -q0/q1 en E_k: sum_i c_i * (-q0)^i * q1^(d-i) = 0.
        poly_A = [[], [1]]
        poly_Ap4 = [[4], [1]]
        b3_4 = fp_trim([(4 * x) % P for x in b_pows[3]])
        poly_Dc = ka_trim([b3_4, [], [], [p0 % P]])

        g = q2
        for bad in (poly_A, poly_Ap4, poly_Dc):
            g = ka_saturate(g, bad, mod_f)

        # Chequeo 1: ¿hay puntos con q2 = q1 = q0 = 0?
        g_all0 = ka_gcd(g, ka_gcd(q1, q0, mod_f), mod_f)

        # Chequeo 2: con q1 != 0, sustituir x0 = -q0/q1 en E_3, E_5, E_4
        g_lin = ka_saturate(g, q1, mod_f)
        neg_q0 = ka_sub([], q0)
        for k in (3, 5, 4):
            plist = eqs_k[k]
            d = len(plist) - 1
            # Evaluar sum_{i=0}^d plist[i] * (-q0)^i * q1^(d-i) mod g_lin
            acc = []
            pow_neg_q0 = [[1]]
            pows_q1 = [[[1]]]
            for _ in range(d):
                pows_q1.append(ka_divmod(ka_mul(pows_q1[-1], q1, mod_f), g_lin, mod_f)[1] if ka_deg(g_lin) > 0 else [])
            for i in range(d + 1):
                if ka_deg(g_lin) <= 0:
                    break
                if plist[i]:
                    term = ka_mul(plist[i], ka_mul(pow_neg_q0, pows_q1[d - i], mod_f), mod_f)
                    acc = ka_add(acc, term)
                pow_neg_q0 = ka_divmod(ka_mul(pow_neg_q0, neg_q0, mod_f), g_lin, mod_f)[1]
            if ka_deg(g_lin) > 0:
                g_lin = ka_gcd(g_lin, acc, mod_f)

        d0 = max(0, ka_deg(g_all0))
        d1 = max(0, ka_deg(g_lin))
        hidden_total += deg_B * (d0 + d1)
        print(f"  [{label:28s}] q2=q1=q0=0: deg={d0}, q2=0 & E2..E5=0: deg={d1}")

    print(f"==> Soluciones genuinas ocultas en q2 = 0: {hidden_total}")


def analyze_bring_jerrard_slice():
    print("\n" + "=" * 74)
    print("PARTE 2: PARAMETRIZACIÓN CERRADA DE BRING-JERRARD (p_7 = p_6 = p_5 = 0)")
    t0 = time.time()
    x0, A, B, c, u = sp.symbols("x0 A B c u")
    F0, Fc, Fx, Fy, Dg = build_blocks(x0, A, B, u)
    cF0, cFc, cFx, cFy, cDg = (poly_coeffs_u(f, u) for f in (F0, Fc, Fx, Fy, Dg))

    # Resolver triangularmente [u^7] = [u^6] = [u^5] = 0 para (s_xg, y1t, g1t)
    R0 = [cF0[k] + c * cFc[k] for k in range(9)]
    s_xg = sp.factor(-R0[7] / cFx[7])
    y1t = sp.factor(-(R0[6] + cFx[6] * s_xg) / cFy[6])
    g1t = sp.factor(-(R0[5] + cFx[5] * s_xg + cFy[5] * y1t) / cDg[5])

    print(f"  s_xg = {s_xg}")
    print(f"  y1t  = {y1t}")
    print(f"  g1t  = {g1t}")

    # Extraer h_k(x0, A, B, c) = alpha_k + c * beta_k para k = 8, 4, 3, 2, 1, 0
    # Quitamos el denominador común D_bj = 8 * A * (A + 4) ** 3
    D_bj = 8 * A * (A + 4) ** 3
    h_num = {}
    print("\nCoeficientes de Bring-Jerrard H_BJ(u) tras limpiar denominador A(A+4)^2:")
    for k in [8, 4, 3, 2, 1, 0]:
        expr = sp.expand(sp.cancel(D_bj * (R0[k] + cFx[k] * s_xg + cFy[k] * y1t + cDg[k] * g1t)))
        pc = sp.Poly(expr, c)
        assert pc.degree() <= 1, f"h_{k} no lineal en c!"
        alpha_k = sp.Poly(pc.nth(0), x0, A, B)
        beta_k = sp.Poly(pc.nth(1), x0, A, B)
        h_num[k] = expr
        print(
            f"  h_{k}: alpha deg_tot={alpha_k.total_degree():2d} "
            f"(x0={alpha_k.degree(x0)}, A={alpha_k.degree(A)}, B={alpha_k.degree(B)}), términos={len(alpha_k.terms()):2d} | "
            f"beta deg_tot={beta_k.total_degree():2d} "
            f"(x0={beta_k.degree(x0)}, A={beta_k.degree(A)}, B={beta_k.degree(B)}), términos={len(beta_k.terms()):2d}"
        )

    # Comprobar si h_k factoriza en (x0, A, B, c)
    print("\nFactorización simbólica de h_8, h_0, h_1:")
    for k in [8, 0, 1]:
        print(f"  h_{k} = {sp.factor(h_num[k])}")

    # Parte 3: Rango exacto del Jacobiano de Psi : (x0, A, B, c) -> (p_4, p_3, p_2, p_1, p_0) mod P_JAC
    print("\n" + "=" * 74)
    print(f"PARTE 3: DOMINANCIA DEL CORTE BRING-JERRARD (JACOBIANO MOD {P_JAC})")
    vars4 = (x0, A, B, c)
    pt = {x0: 11, A: 13, B: 17, c: 7}
    h8_val = int(h_num[8].subs(pt)) % P_JAC
    inv_h8 = pow(h8_val, P_JAC - 2, P_JAC)
    dh8 = [int(sp.diff(h_num[8], v).subs(pt)) % P_JAC for v in vars4]

    ks = [4, 3, 2, 1, 0]
    p_vals = [(int(h_num[k].subs(pt)) * inv_h8) % P_JAC for k in ks]
    jac_cols = []
    for j, v in enumerate(vars4):
        col = []
        for idx, k in enumerate(ks):
            dhk = int(sp.diff(h_num[k], v).subs(pt)) % P_JAC
            # d(h_k / h_8) = (dh_k - p_k * dh_8) / h_8
            dpk = ((dhk - p_vals[idx] * dh8[j]) * inv_h8) % P_JAC
            col.append(dpk)
        jac_cols.append(col)

    # Vector tangente de escalamiento p_k -> sigma^(8-k) p_k en sigma = 1: (8 - k) * p_k
    scale_vec = [((8 - k) * p_vals[idx]) % P_JAC for idx, k in enumerate(ks)]

    r_raw = rank_mod_p(jac_cols)
    r_mod_scale = rank_mod_p(jac_cols + [scale_vec]) - rank_mod_p([scale_vec])
    print(f"  Rango de Psi en A^5 (dim 5)           : {r_raw} / 5")
    print(f"  Rango de Psi mod escalamiento (dim 4) : {r_mod_scale} / 4")
    print(f"  (Completado en {time.time() - t0:.2f}s)")


def main():
    check_q2_locus()
    analyze_bring_jerrard_slice()


if __name__ == "__main__":
    main()
module

public import Mathlib.Tactic.Ring

/-!
# Descomposición Afín-Lineal y Eliminación Triangular del Caso 7 (Grado 8)
Formalización en Lean 4 + Mathlib (cero `sorry`).

Demuestra sobre cualquier anillo conmutativo R:
  1. `two_octicPoly_affine_linear`: 2·H(u) es estrictamente afín-lineal en los
     4 parámetros (c, 2·c·x₁, 2·c·y₁, 2·g₁), con parte constante F₀ = 2u·F_g.
  2. `Fg_sub_Fx_sq`: F_g(u) - F_x(u) = 32·u·(T - 4u²)² (cae de grado 7 a grado 5).
  3. `Fx_expansion`, `Fy_expansion`, `Fg_sub_Fx_expansion`: forma triangular exacta
     de los coeficientes [u⁷, u⁶, u⁵] con determinante 2048·A³·(A + 4)³.
-/

@[expose] public section

namespace Origametry41.AL6ab7BringJerrard

variable {R : Type*} [CommRing R]

def tNum (x0 A B u : R) : R := -A * u ^ 2 + 4 * x0 * u - B

def octicH0 (c x0 y0 A B u : R) : R :=
  let T := tNum x0 A B u
  c * (4 - u ^ 2) * T ^ 3
  + 4 * c * u * (-2 * T ^ 2 * (4 * u))
  + (u ^ 3 - c * (4 - u ^ 2) * x0 - 4 * c * u * y0) * (T ^ 2 + 64 * u ^ 2) * (4 * u)

def octicHx (c x0 A B u : R) : R :=
  let T := tNum x0 A B u
  c * (4 - u ^ 2) * (64 * u ^ 2 - T ^ 2) * (4 * u)
  + 4 * c * u * (64 * u ^ 2 * T)

def octicHy (c x0 A B u : R) : R :=
  let T := tNum x0 A B u
  c * (4 - u ^ 2) * (64 * u ^ 2 * T)
  + 4 * c * u * (T ^ 2 - 64 * u ^ 2) * (4 * u)

def octicHg (x0 A B u : R) : R :=
  let T := tNum x0 A B u
  (u ^ 2 + 4) * (T ^ 2 + 64 * u ^ 2) * (4 * u)

def octicPoly (c x0 y0 A B x1 y1 g1 u : R) : R :=
  octicH0 c x0 y0 A B u
  + x1 * octicHx c x0 A B u
  + y1 * octicHy c x0 A B u
  + g1 * octicHg x0 A B u

-- ============================================================================
-- Bloques de la forma afín-lineal en (c, x1t, y1t, g1t)
-- ============================================================================

def F0 (x0 A B u : R) : R :=
  let T := tNum x0 A B u
  8 * u ^ 2 * (u ^ 2 + 4) * (T ^ 2 + 64 * u ^ 2)

def Fc (x0 A B u : R) : R :=
  let T := tNum x0 A B u
  2 * (4 - u ^ 2) * T ^ 3
  - 64 * u ^ 2 * T ^ 2
  - 4 * u * (T ^ 2 + 64 * u ^ 2) * (2 * x0 * (4 - u ^ 2) + u * (B - 4 * A - 8))

def Fx (x0 A B u : R) : R :=
  let T := tNum x0 A B u
  4 * u * (4 - u ^ 2) * (64 * u ^ 2 - T ^ 2) + 256 * u ^ 3 * T

def Fy (x0 A B u : R) : R :=
  let T := tNum x0 A B u
  64 * u ^ 2 * (4 - u ^ 2) * T + 16 * u ^ 2 * (T ^ 2 - 64 * u ^ 2)

def Fg (x0 A B u : R) : R :=
  let T := tNum x0 A B u
  4 * u * (u ^ 2 + 4) * (T ^ 2 + 64 * u ^ 2)

/-- TEOREMA 1: 2·H(u) es exactamente afín-lineal en los 4 parámetros (c, 2cx₁, 2cy₁, 2g₁). -/
theorem two_octicPoly_affine_linear (c x0 y0 g2 A B x1 y1 g1 u : R)
    (hA : g2 - 2 - c * (y0 + 1) = c * A)
    (hB : 4 * (g2 + c * (y0 + 1)) = c * B) :
    2 * octicPoly c x0 y0 A B x1 y1 g1 u =
    F0 x0 A B u + c * Fc x0 A B u +
    (2 * c * x1) * Fx x0 A B u + (2 * c * y1) * Fy x0 A B u + (2 * g1) * Fg x0 A B u := by
  have hcy0 : 8 * c * y0 = c * (B - 4 * A - 8) - 8 := by
    have h1 : 4 * (g2 + c * (y0 + 1)) - 4 * (g2 - 2 - c * (y0 + 1)) = c * B - 4 * (c * A) := by
      rw [hA, hB]
    have h2 : 8 * c * y0 =
        (4 * (g2 + c * (y0 + 1)) - 4 * (g2 - 2 - c * (y0 + 1))) - 8 * c - 8 := by ring
    rw [h2, h1]
    ring
  have hsep :
      2 * octicPoly c x0 y0 A B x1 y1 g1 u -
      (F0 x0 A B u + c * Fc x0 A B u +
       (2 * c * x1) * Fx x0 A B u + (2 * c * y1) * Fy x0 A B u + (2 * g1) * Fg x0 A B u) =
      -4 * u ^ 2 * (tNum x0 A B u ^ 2 + 64 * u ^ 2) *
        (8 * c * y0 - (c * (B - 4 * A - 8) - 8)) := by
    unfold octicPoly octicH0 octicHx octicHy octicHg F0 Fc Fx Fy Fg
    ring
  rw [hcy0] at hsep
  have h0 :
      2 * octicPoly c x0 y0 A B x1 y1 g1 u -
      (F0 x0 A B u + c * Fc x0 A B u +
       (2 * c * x1) * Fx x0 A B u + (2 * c * y1) * Fy x0 A B u + (2 * g1) * Fg x0 A B u) = 0 := by
    rw [hsep]
    ring
  exact sub_eq_zero.mp h0

/-- Relación exacta entre la parte constante y el bloque lineal F_g. -/
theorem F0_eq_2u_Fg (x0 A B u : R) :
    F0 x0 A B u = 2 * u * Fg x0 A B u := by
  unfold F0 Fg
  ring

/-- TEOREMA 2 (Identidad de cuadrado perfecto): F_g - F_x cae de grado 7 a grado 5. -/
theorem Fg_sub_Fx_sq (x0 A B u : R) :
    Fg x0 A B u - Fx x0 A B u = 32 * u * (tNum x0 A B u - 4 * u ^ 2) ^ 2 := by
  unfold Fg Fx
  ring

/-- Cambio de base lineal: s_xg = x1t + g1t triangulariza el sistema [u⁷, u⁶, u⁵]. -/
theorem linear_basis_change (x0 A B x1t y1t g1t u : R) :
    x1t * Fx x0 A B u + y1t * Fy x0 A B u + g1t * Fg x0 A B u =
    (x1t + g1t) * Fx x0 A B u + y1t * Fy x0 A B u + g1t * (Fg x0 A B u - Fx x0 A B u) := by
  ring

-- ============================================================================
-- Expansiones polinómicas exactas y determinante triangular
-- ============================================================================

theorem Fx_expansion (x0 A B u : R) :
    Fx x0 A B u =
      (4 * A ^ 2) * u ^ 7
      + (-32 * A * x0) * u ^ 6
      + (4 * (16 * x0 ^ 2 + 2 * A * B - 4 * A ^ 2 - 64 * A - 64)) * u ^ 5
      + (4 * (-8 * x0 * B + 32 * A * x0 + 256 * x0)) * u ^ 4
      + (4 * (B ^ 2 - 64 * x0 ^ 2 - 8 * A * B - 64 * B + 256)) * u ^ 3
      + (128 * x0 * B) * u ^ 2
      + (-16 * B ^ 2) * u := by
  unfold Fx tNum
  ring

theorem Fy_expansion (x0 A B u : R) :
    Fy x0 A B u =
      (16 * A * (A + 4)) * u ^ 6
      + (-128 * x0 * (A + 2)) * u ^ 5
      + (16 * (16 * x0 ^ 2 + 2 * B * (A + 2) - 16 * (A + 4))) * u ^ 4
      + (-128 * x0 * (B - 8)) * u ^ 3
      + (16 * B * (B - 16)) * u ^ 2 := by
  unfold Fy tNum
  ring

theorem Fg_sub_Fx_expansion (x0 A B u : R) :
    Fg x0 A B u - Fx x0 A B u =
      (32 * (A + 4) ^ 2) * u ^ 5
      + (-256 * (A + 4) * x0) * u ^ 4
      + (32 * (16 * x0 ^ 2 + 2 * (A + 4) * B)) * u ^ 3
      + (-256 * x0 * B) * u ^ 2
      + (32 * B ^ 2) * u := by
  rw [Fg_sub_Fx_sq]
  unfold tNum
  ring

/-- TEOREMA 3: Determinante exacto del sistema 3×3 en [u⁷, u⁶, u⁵] en la base (F_x, F_y, F_g). -/
theorem bring_jerrard_elim_det (A x0 fx5 fy5 : R) :
    let m11 := 4 * A ^ 2
    let m12 := (0 : R)
    let m13 := 4 * A ^ 2
    let m21 := -32 * A * x0
    let m22 := 16 * A * (A + 4)
    let m23 := -32 * A * x0
    let m31 := fx5
    let m32 := fy5
    let m33 := fx5 + 32 * (A + 4) ^ 2
    m11 * (m22 * m33 - m23 * m32) - m12 * (m21 * m33 - m23 * m31) +
    m13 * (m21 * m32 - m22 * m31) =
    2048 * A ^ 3 * (A + 4) ^ 3 := by
  ring

end Origametry41.AL6ab7BringJerrard

end

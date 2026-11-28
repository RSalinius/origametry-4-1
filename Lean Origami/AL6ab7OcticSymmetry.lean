module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Simetría u ↦ -u, Cancelación Cuadrática en x₀ y Eliminación Bring–Jerrard del Caso 7
Formalización en Lean 4 + Mathlib (cero `sorry`).

Demuestra sobre cualquier anillo conmutativo R (y cuerpo K para la eliminación racional):
  1. `octicPoly_neg_u` y `affine_linear_neg_u`: la reflexión respecto al eje y
     (x₀, x₁, g₁, u) ↦ (-x₀, -x₁, -g₁, -u) deja invariante H(u), lo cual implica
     que la hipersuperficie V ⊂ A⁸ es invariante bajo p_k ↦ (-1)^k p_k y la
     ecuación de escalamiento v = σ u depende únicamente de λ = σ².
  2. `F0_expansion` y `Fc_expansion`: expansión completa de F₀ y F_c; todos los
     términos cúbicos x₀³ se cancelan idénticamente, por lo que 2·H(u) es a lo sumo
     cuadrática en x₀.
  3. `bring_jerrard_u7_elim`: en el corte de Bring–Jerrard (p₇ = 0), el parámetro
     lineal s_xg = 4 x₀ (cA + 4) / A anula exactamente el coeficiente de u⁷.
-/

@[expose] public section

namespace Origametry41.AL6ab7OcticSymmetry

section CommRingSection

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

-- ============================================================================
-- 1. Simetría exacta de reflexión respecto al eje y (u ↦ -u)
-- ============================================================================

theorem tNum_neg_u (x0 A B u : R) :
    tNum (-x0) A B (-u) = tNum x0 A B u := by
  unfold tNum; ring

/-- TEOREMA 1: Invariancia de `octicPoly` bajo la involución geométrica u ↦ -u. -/
theorem octicPoly_neg_u (c x0 y0 A B x1 y1 g1 u : R) :
    octicPoly c (-x0) y0 A B (-x1) y1 (-g1) (-u) =
    octicPoly c x0 y0 A B x1 y1 g1 u := by
  unfold octicPoly octicH0 octicHx octicHy octicHg tNum
  ring

/-- Paridad exacta de cada uno de los cinco bloques afín-lineales bajo u ↦ -u. -/
theorem blocks_parity_neg_u (x0 A B u : R) :
    F0 (-x0) A B (-u) = F0 x0 A B u ∧
    Fc (-x0) A B (-u) = Fc x0 A B u ∧
    Fx (-x0) A B (-u) = -Fx x0 A B u ∧
    Fy (-x0) A B (-u) = Fy x0 A B u ∧
    Fg (-x0) A B (-u) = -Fg x0 A B u := by
  unfold F0 Fc Fx Fy Fg tNum
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Invariancia de la representación afín-lineal completa bajo (x₀, s_xg, g₁t, u) ↦ (-x₀, -s_xg, -g₁t, -u). -/
theorem affine_linear_neg_u (c x0 A B s_xg y1t g1t u : R) :
    F0 (-x0) A B (-u) + c * Fc (-x0) A B (-u)
    + (-s_xg) * Fx (-x0) A B (-u) + y1t * Fy (-x0) A B (-u)
    + (-g1t) * (Fg (-x0) A B (-u) - Fx (-x0) A B (-u)) =
    F0 x0 A B u + c * Fc x0 A B u
    + s_xg * Fx x0 A B u + y1t * Fy x0 A B u
    + g1t * (Fg x0 A B u - Fx x0 A B u) := by
  rcases blocks_parity_neg_u x0 A B u with ⟨h0, hc, hx, hy, hg⟩
  rw [h0, hc, hx, hy, hg]
  ring

-- ============================================================================
-- 2. Expansiones completas de F₀ y F_c (cancelación exacta de x₀³)
-- ============================================================================

theorem F0_expansion (x0 A B u : R) :
    F0 x0 A B u =
      (8 * A ^ 2) * u ^ 8
      + (-64 * A * x0) * u ^ 7
      + (128 * x0 ^ 2 + 16 * A * B + 32 * A ^ 2 + 512) * u ^ 6
      + (-64 * B * x0 - 256 * A * x0) * u ^ 5
      + (8 * B ^ 2 + 512 * x0 ^ 2 + 64 * A * B + 2048) * u ^ 4
      + (-256 * B * x0) * u ^ 3
      + (32 * B ^ 2) * u ^ 2 := by
  unfold F0 tNum
  ring

/-- TEOREMA 2: Expansión completa de F_c(u). Todos los términos x₀³ y A·B·x₀
    se cancelan idénticamente, haciendo a toda la óctica cuadrática en x₀. -/
theorem Fc_expansion (x0 A B u : R) :
    Fc x0 A B u =
      (2 * A ^ 3) * u ^ 8
      + (-16 * A ^ 2 * x0) * u ^ 7
      + (8 * A ^ 3 - 32 * A ^ 2 + 2 * A ^ 2 * B + 32 * A * x0 ^ 2) * u ^ 6
      + (-64 * A ^ 2 * x0 + 256 * A * x0 + 512 * x0) * u ^ 5
      + (-2 * A * B ^ 2 - 32 * B * x0 ^ 2 + 8 * A ^ 2 * B + 128 * A * x0 ^ 2
         - 512 * x0 ^ 2 - 64 * A * B - 256 * B + 1024 * A + 2048) * u ^ 4
      + (16 * B ^ 2 * x0 + 256 * B * x0 - 2048 * x0) * u ^ 3
      + (-2 * B ^ 3 - 8 * A * B ^ 2 - 128 * B * x0 ^ 2 - 32 * B ^ 2) * u ^ 2
      + (64 * B ^ 2 * x0) * u
      + (-8 * B ^ 3) := by
  unfold Fc tNum
  ring

end CommRingSection

section FieldSection

variable {K : Type*} [Field K]

/-- TEOREMA 3: En el corte de Bring–Jerrard (p₇ = 0), elegir s_xg = 4 x₀ (cA + 4) / A
    anula idénticamente el coeficiente de u⁷ en F₀ + c F_c + s_xg F_x. -/
theorem bring_jerrard_u7_elim (c x0 A _B : K) (_hA : A ≠ 0) :
    let s_xg := 4 * x0 * (c * A + 4) / A
    (-64 * A * x0) + c * (-16 * A ^ 2 * x0) + s_xg * (4 * A ^ 2) = 0 := by
  dsimp only
  field_simp [_hA]
  ring

end FieldSection

end Origametry41.AL6ab7OcticSymmetry

end

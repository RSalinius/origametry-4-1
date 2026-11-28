module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Reducción Cerrada de AL6ab7aa (Caso 7) a una Óctica Explícita Afín-Lineal
Formalización en Lean 4 + Mathlib (cero `sorry`).

Demuestra que en la subfamilia de AL6ab7aa con directrices paralelas (s = 0),
forma canónica (M₁ : x + g₁ = 0, M₂ : y + g₂ = 0) y Q₂ = P₁ = (0, 1):
  1. La segunda incidencia despeja racionalmente t = (-A u² + 4 x₀ u - B) / (4 u).
  2. La primera incidencia equivale (sin resultantes) a una única ecuación de
     grado 8 en u: H(u) = H₀(u) + x₁ H_x(u) + y₁ H_y(u) + g₁ H_g(u) = 0.
  3. H(u) es homogéneamente de grado 8, con coeficiente líder A²(cA + 4),
     término constante -4cB³, y términos lineales (x₁, y₁, g₁) soportados en u¹..u⁷.
-/

@[expose] public section

namespace Origametry41.AL6ab7Octic

section CommRingSection

variable {R : Type*} [CommRing R]

def refX (x y t : R) : R := (4 - t ^ 2) * x + 4 * t * y + t ^ 3
def refY (x y t : R) : R := 4 * t * x + (t ^ 2 - 4) * y - 2 * t ^ 2
def refZ (t : R) : R := t ^ 2 + 4

def dualU (α β u : R) : R := α * (4 - u ^ 2) + 4 * β * u
def dualV (α β u : R) : R := β * (u ^ 2 - 4) + 4 * α * u
def dualW (α β γ u : R) : R := α * u ^ 3 + (γ - 2 * β) * u ^ 2 + 4 * γ

def globalU (c s α β u : R) : R := c * dualU α β u - s * dualV α β u
def globalV (c s α β u : R) : R := s * dualU α β u + c * dualV α β u
def globalW (c s x0 y0 α β γ u : R) : R :=
  dualW α β γ u - globalU c s α β u * x0 - globalV c s α β u * y0

def incAL7 (c s x0 y0 x y α β γ t u : R) : R :=
  globalU c s α β u * refX x y t +
  globalV c s α β u * refY x y t +
  globalW c s x0 y0 α β γ u * refZ t

/-- TEOREMA 1: Factorización exacta de eq2 en el Caso 7 (s = 0, Q₂ = (0,1), M₂ : y + g₂ = 0). -/
theorem eq2_parallel_focus_factor (c x0 y0 g2 t u : R) :
    incAL7 c 0 x0 y0 0 1 0 1 g2 t u =
    refZ t * (4 * c * u * (t - x0) + (g2 - 2 - c * (y0 + 1)) * u ^ 2 + 4 * (g2 + c * (y0 + 1))) := by
  unfold incAL7 globalW globalU globalV dualU dualV dualW refX refY refZ
  ring

-- ============================================================================
-- Óctica explícita H(u) = H₀(u) + x₁ H_x(u) + y₁ H_y(u) + g₁ H_g(u)
-- ============================================================================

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
-- Versión homogénea de grado 8 en (u, w) para certificar grado, líder y cte.
-- ============================================================================

def tNumHom (x0 A B u w : R) : R := -A * u ^ 2 + 4 * x0 * u * w - B * w ^ 2

def octicH0Hom (c x0 y0 A B u w : R) : R :=
  let T := tNumHom x0 A B u w
  c * (4 * w ^ 2 - u ^ 2) * T ^ 3
  + 4 * c * u * (-2 * T ^ 2 * (4 * u)) * w ^ 2
  + (u ^ 3 - c * (4 * w ^ 2 - u ^ 2) * x0 * w - 4 * c * u * y0 * w ^ 2)
      * (T ^ 2 + 64 * u ^ 2 * w ^ 2) * (4 * u)

def octicHxHom (c x0 A B u w : R) : R :=
  let T := tNumHom x0 A B u w
  c * (4 * w ^ 2 - u ^ 2) * (64 * u ^ 2 * w ^ 2 - T ^ 2) * (4 * u) * w
  + 4 * c * u * (64 * u ^ 2 * T) * w ^ 3

def octicHyHom (c x0 A B u w : R) : R :=
  let T := tNumHom x0 A B u w
  c * (4 * w ^ 2 - u ^ 2) * (64 * u ^ 2 * T) * w ^ 2
  + 4 * c * u * (T ^ 2 - 64 * u ^ 2 * w ^ 2) * (4 * u) * w ^ 2

def octicHgHom (x0 A B u w : R) : R :=
  let T := tNumHom x0 A B u w
  (u ^ 2 + 4 * w ^ 2) * (T ^ 2 + 64 * u ^ 2 * w ^ 2) * (4 * u) * w

def octicPolyHom (c x0 y0 A B x1 y1 g1 u w : R) : R :=
  octicH0Hom c x0 y0 A B u w
  + x1 * octicHxHom c x0 A B u w
  + y1 * octicHyHom c x0 A B u w
  + g1 * octicHgHom x0 A B u w

/-- Deshomogeneización: en w = 1 recuperamos exactamente `octicPoly`. -/
theorem octicPolyHom_dehom (c x0 y0 A B x1 y1 g1 u : R) :
    octicPolyHom c x0 y0 A B x1 y1 g1 u 1 = octicPoly c x0 y0 A B x1 y1 g1 u := by
  unfold octicPolyHom octicH0Hom octicHxHom octicHyHom octicHgHom tNumHom
         octicPoly octicH0 octicHx octicHy octicHg tNum
  ring

/-- Homogeneidad exacta de grado 8 en (u, w). -/
theorem octicPolyHom_hom (c x0 y0 A B x1 y1 g1 u w lam : R) :
    octicPolyHom c x0 y0 A B x1 y1 g1 (lam * u) (lam * w) =
    lam ^ 8 * octicPolyHom c x0 y0 A B x1 y1 g1 u w := by
  unfold octicPolyHom octicH0Hom octicHxHom octicHyHom octicHgHom tNumHom
  ring

/-- Coeficiente líder (u⁸) exacto: A²(cA + 4), independiente de (x₁, y₁, g₁). -/
theorem octicPoly_leading_coeff (c x0 y0 A B x1 y1 g1 : R) :
    octicPolyHom c x0 y0 A B x1 y1 g1 1 0 = A ^ 2 * (c * A + 4) := by
  unfold octicPolyHom octicH0Hom octicHxHom octicHyHom octicHgHom tNumHom
  ring

/-- Término constante (u⁰) exacto: -4cB³, independiente de (x₁, y₁, g₁). -/
theorem octicPoly_at_zero (c x0 y0 A B x1 y1 g1 : R) :
    octicPoly c x0 y0 A B x1 y1 g1 0 = -4 * c * B ^ 3 := by
  unfold octicPoly octicH0 octicHx octicHy octicHg tNum
  ring

/-- Los tres bloques lineales H_x, H_y, H_g se anulan en u = 0 y en u = ∞ (soportados en u¹..u⁷). -/
theorem linear_blocks_support (c x0 A B : R) :
    octicHxHom c x0 A B 1 0 = 0 ∧ octicHyHom c x0 A B 1 0 = 0 ∧ octicHgHom x0 A B 1 0 = 0 ∧
    octicHx c x0 A B 0 = 0 ∧ octicHy c x0 A B 0 = 0 ∧ octicHg x0 A B 0 = 0 := by
  unfold octicHxHom octicHyHom octicHgHom octicHx octicHy octicHg tNumHom tNum
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

end CommRingSection

section FieldSection

variable {K : Type*} [Field K]

/-- Sustitución exacta de t = tNum / (4 u) en eq1. -/
theorem octicPoly_eq_incAL7 (c x0 y0 A B x1 y1 g1 u : K)
    (h4 : (4 : K) ≠ 0) (hu : u ≠ 0) :
    (4 * u) ^ 3 * incAL7 c 0 x0 y0 x1 y1 1 0 g1 (tNum x0 A B u / (4 * u)) u =
    octicPoly c x0 y0 A B x1 y1 g1 u := by
  unfold incAL7 globalW globalU globalV dualU dualV dualW refX refY refZ
         octicPoly octicH0 octicHx octicHy octicHg tNum
  have h4u : (4 : K) * u ≠ 0 := mul_ne_zero h4 hu
  field_simp [h4u]
  ring

/-- TEOREMA PRINCIPAL DE EQUIVALENCIA (Caso 7 de AL6ab7aa):
    Fuera de los lugares degenerados (t²+4 ≠ 0, c ≠ 0, u ≠ 0, char ≠ 2),
    el sistema de 2 pliegues AL6ab7aa equivale exactamente a:
      t = (-A u² + 4 x₀ u - B) / (4 u)   ∧   octicPoly(u) = 0. -/
theorem case7_system_iff_octic (c x0 y0 g2 A B x1 y1 g1 t u : K)
    (h4 : (4 : K) ≠ 0) (hc : c ≠ 0) (hu : u ≠ 0) (hz : refZ t ≠ 0)
    (hA : g2 - 2 - c * (y0 + 1) = c * A)
    (hB : 4 * (g2 + c * (y0 + 1)) = c * B) :
    (incAL7 c 0 x0 y0 x1 y1 1 0 g1 t u = 0 ∧ incAL7 c 0 x0 y0 0 1 0 1 g2 t u = 0) ↔
    (t = tNum x0 A B u / (4 * u) ∧ octicPoly c x0 y0 A B x1 y1 g1 u = 0) := by
  have h4u : (4 : K) * u ≠ 0 := mul_ne_zero h4 hu
  have h4cu : 4 * c * u ≠ 0 := mul_ne_zero (mul_ne_zero h4 hc) hu
  have heq2 : incAL7 c 0 x0 y0 0 1 0 1 g2 t u = 0 ↔ t = tNum x0 A B u / (4 * u) := by
    rw [eq2_parallel_focus_factor, hA, hB, mul_eq_zero]
    have hlin : 4 * c * u * (t - x0) + c * A * u ^ 2 + c * B = 0 ↔
                t = tNum x0 A B u / (4 * u) := by
      unfold tNum
      constructor
      · intro h
        apply (eq_div_iff h4u).mpr
        have hc0 : c * (t * (4 * u) - (-A * u ^ 2 + 4 * x0 * u - B)) = 0 := by
          calc c * (t * (4 * u) - (-A * u ^ 2 + 4 * x0 * u - B))
              = 4 * c * u * (t - x0) + c * A * u ^ 2 + c * B := by ring
            _ = 0 := h
        have hsub : t * (4 * u) - (-A * u ^ 2 + 4 * x0 * u - B) = 0 :=
          (mul_eq_zero.mp hc0).resolve_left hc
        exact sub_eq_zero.mp hsub
      · intro ht
        rw [ht]
        field_simp [h4u]
        ring
    constructor
    · intro h
      exact hlin.mp (h.resolve_left hz)
    · intro ht
      exact Or.inr (hlin.mpr ht)
  constructor
  · rintro ⟨h1, h2⟩
    have ht : t = tNum x0 A B u / (4 * u) := heq2.mp h2
    refine ⟨ht, ?_⟩
    rw [← octicPoly_eq_incAL7 c x0 y0 A B x1 y1 g1 u h4 hu, ← ht, h1, mul_zero]
  · rintro ⟨ht, ho⟩
    refine ⟨?_, heq2.mpr ht⟩
    have hmul : (4 * u) ^ 3 * incAL7 c 0 x0 y0 x1 y1 1 0 g1 t u = 0 := by
      rw [ht, octicPoly_eq_incAL7 c x0 y0 A B x1 y1 g1 u h4 hu, ho]
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 h4u)

end FieldSection

end Origametry41.AL6ab7Octic

end

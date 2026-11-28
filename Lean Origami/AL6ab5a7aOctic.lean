module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Reducción Cerrada de AL6ab5a7a (Q₁ = P₁) a una Óctica 5-Lineal y Desacople Cúbico (s = 0)
Formalización en Lean 4 + Mathlib (cero `sorry`).

Demuestra:
  1. `eq_AL5a_focus_factor`: en Q₁ = P₁ = (0, 1), AL5a despeja racionalmente t = T(u) / E(u).
  2. `octic5a7a_eq_lin`: la óctica resultante H(u) es homogéneamente lineal en el
     vector 5D (α, β, γ, p, q) con p = α·x₂ + β·y₂, q = β·x₂ - α·y₂.
  3. `octic5a7aHom_hom` y `octic5a7a_leading_coeff`: H(u) tiene grado exacto 8 con
     coeficiente líder c·α - s·β.
  4. `octic5a7a_parallel_p0_decoupled`: para directrices paralelas (s = 0), el término
     constante mónico colapsa a p₀ = 4 · (-4·c·(1 + y₀))³, independiente de (α, β, γ, x₂, y₂, x₀).
  5. `al6ab5a7a_system_iff_octic`: equivalencia exacta sobre cualquier cuerpo K entre el
     sistema de 2 pliegues AL6ab5a7a (Q₁ = P₁) y H(u) = 0.
-/

@[expose] public section

namespace Origametry41.AL6ab5a7aOctic

section CommRingSection

variable {R : Type*} [CommRing R]

-- ============================================================================
-- 1. Reflexiones e incidencias AL5a y AL7a
-- ============================================================================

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

/-- Incidencia AL5a: Ref_{a(t)}(Q₁) pertenece al pliegue b(u) : 2u·x_b - 4·y_b - u² = 0. -/
def incAL5a (c s x0 y0 x y t u : R) : R :=
  let ug := 2 * c * u + 4 * s
  let vg := 2 * s * u - 4 * c
  let wg := -u ^ 2 - ug * x0 - vg * y0
  ug * refX x y t + vg * refY x y t + wg * refZ t

/-- Incidencia AL7a: Ref_{a(t)}(Q₂) pertenece a Ref_{b(u)}(M). -/
def incAL7 (c s x0 y0 x y α β γ t u : R) : R :=
  globalU c s α β u * refX x y t +
  globalV c s α β u * refY x y t +
  globalW c s x0 y0 α β γ u * refZ t

def E_den (c s u : R) : R := 2 * c * u + 4 * s
def T_num (c s x0 y0 u : R) : R :=
  u ^ 2 + (2 * c * x0 + 2 * s * (1 + y0)) * u + (4 * s * x0 - 4 * c * (1 + y0))

/-- TEOREMA 1: En Q₁ = P₁ = (0, 1), AL5a se factoriza linealmente en t. -/
theorem eq_AL5a_focus_factor (c s x0 y0 t u : R) :
    incAL5a c s x0 y0 0 1 t u = refZ t * (E_den c s u * t - T_num c s x0 y0 u) := by
  unfold incAL5a refX refY refZ E_den T_num
  ring

-- ============================================================================
-- 2. Óctica cerrada H(u) y su forma homogéneamente lineal en (α, β, γ, p, q)
-- ============================================================================

def refX_sc (x y T E : R) : R := (4 * E ^ 2 - T ^ 2) * E * x + 4 * T * E ^ 2 * y + T ^ 3
def refY_sc (x y T E : R) : R := 4 * T * E ^ 2 * x + (T ^ 2 - 4 * E ^ 2) * E * y - 2 * T ^ 2 * E
def refZ_sc (T E : R) : R := (T ^ 2 + 4 * E ^ 2) * E

def octic5a7aStep (c s x0 y0 x2 y2 α β γ T E u : R) : R :=
  globalU c s α β u * refX_sc x2 y2 T E +
  globalV c s α β u * refY_sc x2 y2 T E +
  globalW c s x0 y0 α β γ u * refZ_sc T E

def octic5a7aLinStep (c s x0 y0 α β γ p q T E u : R) : R :=
  let Asc := (4 - u ^ 2) * (4 * E ^ 2 - T ^ 2) * E + 16 * u * T * E ^ 2
  let Bsc := 4 * T * E ^ 2 * (4 - u ^ 2) - 4 * u * (4 * E ^ 2 - T ^ 2) * E
  (c * Asc + s * Bsc) * p + (s * Asc - c * Bsc) * q +
  globalU c s α β u * T ^ 3 +
  globalV c s α β u * (-2 * T ^ 2 * E) +
  globalW c s x0 y0 α β γ u * refZ_sc T E

def octic5a7a (c s x0 y0 x2 y2 α β γ u : R) : R :=
  octic5a7aStep c s x0 y0 x2 y2 α β γ (T_num c s x0 y0 u) (E_den c s u) u

def octic5a7aLin (c s x0 y0 α β γ p q u : R) : R :=
  octic5a7aLinStep c s x0 y0 α β γ p q (T_num c s x0 y0 u) (E_den c s u) u

theorem octic5a7aStep_eq_lin (c s x0 y0 x2 y2 α β γ T E u : R) :
    octic5a7aStep c s x0 y0 x2 y2 α β γ T E u =
    octic5a7aLinStep c s x0 y0 α β γ (α * x2 + β * y2) (β * x2 - α * y2) T E u := by
  unfold octic5a7aStep octic5a7aLinStep globalW globalU globalV dualU dualV dualW
         refX_sc refY_sc refZ_sc
  ring

/-- TEOREMA 2: La óctica cerrada de AL6ab5a7a (Q₁ = P₁) es homogéneamente lineal
    en el vector 5D (α, β, γ, p, q). -/
theorem octic5a7a_eq_lin (c s x0 y0 x2 y2 α β γ u : R) :
    octic5a7a c s x0 y0 x2 y2 α β γ u =
    octic5a7aLin c s x0 y0 α β γ (α * x2 + β * y2) (β * x2 - α * y2) u :=
  octic5a7aStep_eq_lin c s x0 y0 x2 y2 α β γ (T_num c s x0 y0 u) (E_den c s u) u

-- ============================================================================
-- 3. Homogeneización exacta de grado 8, coeficiente líder y término constante
-- ============================================================================

def E_denHom (c s u w : R) : R := 2 * c * u + 4 * s * w
def T_numHom (c s x0 y0 u w : R) : R :=
  u ^ 2 + (2 * c * x0 + 2 * s * (1 + y0)) * u * w + (4 * s * x0 - 4 * c * (1 + y0)) * w ^ 2

def dualUHom (α β u w : R) : R := α * (4 * w ^ 2 - u ^ 2) + 4 * β * u * w
def dualVHom (α β u w : R) : R := β * (u ^ 2 - 4 * w ^ 2) + 4 * α * u * w
def dualWHom (α β γ u w : R) : R := α * u ^ 3 + (γ - 2 * β) * u ^ 2 * w + 4 * γ * w ^ 3

def globalUHom (c s α β u w : R) : R := c * dualUHom α β u w - s * dualVHom α β u w
def globalVHom (c s α β u w : R) : R := s * dualUHom α β u w + c * dualVHom α β u w
def globalWHom (c s x0 y0 α β γ u w : R) : R :=
  dualWHom α β γ u w - globalUHom c s α β u w * x0 * w - globalVHom c s α β u w * y0 * w

def refX_scHom (x y T E w : R) : R :=
  (4 * E ^ 2 * w ^ 2 - T ^ 2) * E * x * w + 4 * T * E ^ 2 * y * w ^ 2 + T ^ 3
def refY_scHom (x y T E w : R) : R :=
  4 * T * E ^ 2 * x * w ^ 2 + (T ^ 2 - 4 * E ^ 2 * w ^ 2) * E * y * w - 2 * T ^ 2 * E * w
def refZ_scHom (T E w : R) : R := (T ^ 2 + 4 * E ^ 2 * w ^ 2) * E

def octic5a7aHom (c s x0 y0 x2 y2 α β γ u w : R) : R :=
  let E := E_denHom c s u w
  let T := T_numHom c s x0 y0 u w
  globalUHom c s α β u w * refX_scHom x2 y2 T E w +
  globalVHom c s α β u w * refY_scHom x2 y2 T E w +
  globalWHom c s x0 y0 α β γ u w * refZ_scHom T E w

theorem octic5a7aHom_dehom (c s x0 y0 x2 y2 α β γ u : R) :
    octic5a7aHom c s x0 y0 x2 y2 α β γ u 1 = octic5a7a c s x0 y0 x2 y2 α β γ u := by
  unfold octic5a7aHom octic5a7a octic5a7aStep globalWHom globalUHom globalVHom
         dualUHom dualVHom dualWHom refX_scHom refY_scHom refZ_scHom E_denHom T_numHom
         globalW globalU globalV dualU dualV dualW refX_sc refY_sc refZ_sc E_den T_num
  ring

/-- TEOREMA 3: Homogeneidad exacta de grado 8 en (u, w). -/
theorem octic5a7aHom_hom (c s x0 y0 x2 y2 α β γ u w lam : R) :
    octic5a7aHom c s x0 y0 x2 y2 α β γ (lam * u) (lam * w) =
    lam ^ 8 * octic5a7aHom c s x0 y0 x2 y2 α β γ u w := by
  have hE : E_denHom c s (lam * u) (lam * w) = lam * E_denHom c s u w := by
    unfold E_denHom; ring
  have hT : T_numHom c s x0 y0 (lam * u) (lam * w) = lam ^ 2 * T_numHom c s x0 y0 u w := by
    unfold T_numHom; ring
  have hU : globalUHom c s α β (lam * u) (lam * w) = lam ^ 2 * globalUHom c s α β u w := by
    unfold globalUHom dualUHom dualVHom; ring
  have hV : globalVHom c s α β (lam * u) (lam * w) = lam ^ 2 * globalVHom c s α β u w := by
    unfold globalVHom dualUHom dualVHom; ring
  have hW : globalWHom c s x0 y0 α β γ (lam * u) (lam * w) =
      lam ^ 3 * globalWHom c s x0 y0 α β γ u w := by
    unfold globalWHom globalUHom globalVHom dualUHom dualVHom dualWHom; ring
  have hX : ∀ T E : R, refX_scHom x2 y2 (lam ^ 2 * T) (lam * E) (lam * w) =
      lam ^ 6 * refX_scHom x2 y2 T E w := fun T E => by unfold refX_scHom; ring
  have hY : ∀ T E : R, refY_scHom x2 y2 (lam ^ 2 * T) (lam * E) (lam * w) =
      lam ^ 6 * refY_scHom x2 y2 T E w := fun T E => by unfold refY_scHom; ring
  have hZ : ∀ T E : R, refZ_scHom (lam ^ 2 * T) (lam * E) (lam * w) =
      lam ^ 5 * refZ_scHom T E w := fun T E => by unfold refZ_scHom; ring
  simp only [octic5a7aHom]
  rw [hE, hT, hU, hV, hW, hX, hY, hZ]
  ring

/-- Coeficiente líder (u⁸) exacto: c·α - s·β. -/
theorem octic5a7a_leading_coeff (c s x0 y0 x2 y2 α β γ : R) :
    octic5a7aHom c s x0 y0 x2 y2 α β γ 1 0 = c * α - s * β := by
  unfold octic5a7aHom globalWHom globalUHom globalVHom dualUHom dualVHom dualWHom
         refX_scHom refY_scHom refZ_scHom E_denHom T_numHom
  ring

/-- En directrices paralelas (s = 0), el término constante (u⁰) es 4·c·α·(-4·c·(1 + y₀))³. -/
theorem octic5a7a_parallel_at_zero (c x0 y0 x2 y2 α β γ : R) :
    octic5a7a c 0 x0 y0 x2 y2 α β γ 0 = 4 * c * α * (-4 * c * (1 + y0)) ^ 3 := by
  unfold octic5a7a octic5a7aStep globalW globalU globalV dualU dualV dualW
         refX_sc refY_sc refZ_sc E_den T_num
  ring

end CommRingSection

section FieldSection

variable {K : Type*} [Field K]

/-- TEOREMA 4 (Desacople Cúbico para s = 0):
    El término constante mónico p₀ = H(0)/[u⁸]H es exactamente 4·(-4·c·(1 + y₀))³,
    independiente de (α, β, γ, x₂, y₂, x₀). -/
theorem octic5a7a_parallel_p0_decoupled (c x0 y0 x2 y2 α β γ : K)
    (hc : c ≠ 0) (hα : α ≠ 0) :
    octic5a7a c 0 x0 y0 x2 y2 α β γ 0 / octic5a7aHom c 0 x0 y0 x2 y2 α β γ 1 0 =
    4 * (-4 * c * (1 + y0)) ^ 3 := by
  rw [octic5a7a_parallel_at_zero, octic5a7a_leading_coeff]
  have hlc : c * α - 0 * β = c * α := by ring
  rw [hlc]
  have hne : c * α ≠ 0 := mul_ne_zero hc hα
  rw [div_eq_iff hne]
  ring

theorem refX_div (x y T E : K) (hE : E ≠ 0) :
    E ^ 3 * refX x y (T / E) = refX_sc x y T E := by
  unfold refX refX_sc
  have h1 : E * (T / E) = T := mul_div_cancel₀ T hE
  calc E ^ 3 * ((4 - (T / E) ^ 2) * x + 4 * (T / E) * y + (T / E) ^ 3)
      = (4 * E ^ 2 - (E * (T / E)) ^ 2) * E * x +
        4 * (E * (T / E)) * E ^ 2 * y + (E * (T / E)) ^ 3 := by ring
    _ = (4 * E ^ 2 - T ^ 2) * E * x + 4 * T * E ^ 2 * y + T ^ 3 := by rw [h1]

theorem refY_div (x y T E : K) (hE : E ≠ 0) :
    E ^ 3 * refY x y (T / E) = refY_sc x y T E := by
  unfold refY refY_sc
  have h1 : E * (T / E) = T := mul_div_cancel₀ T hE
  calc E ^ 3 * (4 * (T / E) * x + ((T / E) ^ 2 - 4) * y - 2 * (T / E) ^ 2)
      = 4 * (E * (T / E)) * E ^ 2 * x +
        ((E * (T / E)) ^ 2 - 4 * E ^ 2) * E * y - 2 * (E * (T / E)) ^ 2 * E := by ring
    _ = 4 * T * E ^ 2 * x + (T ^ 2 - 4 * E ^ 2) * E * y - 2 * T ^ 2 * E := by rw [h1]

theorem refZ_div (T E : K) (hE : E ≠ 0) :
    E ^ 3 * refZ (T / E) = refZ_sc T E := by
  unfold refZ refZ_sc
  have h1 : E * (T / E) = T := mul_div_cancel₀ T hE
  calc E ^ 3 * ((T / E) ^ 2 + 4)
      = ((E * (T / E)) ^ 2 + 4 * E ^ 2) * E := by ring
    _ = (T ^ 2 + 4 * E ^ 2) * E := by rw [h1]

theorem octic5a7a_eq_incAL7 (c s x0 y0 x2 y2 α β γ u : K)
    (hE : E_den c s u ≠ 0) :
    E_den c s u ^ 3 * incAL7 c s x0 y0 x2 y2 α β γ (T_num c s x0 y0 u / E_den c s u) u =
    octic5a7a c s x0 y0 x2 y2 α β γ u := by
  unfold incAL7 octic5a7a octic5a7aStep
  calc E_den c s u ^ 3 *
        (globalU c s α β u * refX x2 y2 (T_num c s x0 y0 u / E_den c s u) +
         globalV c s α β u * refY x2 y2 (T_num c s x0 y0 u / E_den c s u) +
         globalW c s x0 y0 α β γ u * refZ (T_num c s x0 y0 u / E_den c s u))
      = globalU c s α β u * (E_den c s u ^ 3 * refX x2 y2 (T_num c s x0 y0 u / E_den c s u)) +
        globalV c s α β u * (E_den c s u ^ 3 * refY x2 y2 (T_num c s x0 y0 u / E_den c s u)) +
        globalW c s x0 y0 α β γ u * (E_den c s u ^ 3 * refZ (T_num c s x0 y0 u / E_den c s u)) := by ring
    _ = globalU c s α β u * refX_sc x2 y2 (T_num c s x0 y0 u) (E_den c s u) +
        globalV c s α β u * refY_sc x2 y2 (T_num c s x0 y0 u) (E_den c s u) +
        globalW c s x0 y0 α β γ u * refZ_sc (T_num c s x0 y0 u) (E_den c s u) := by
          rw [refX_div _ _ _ _ hE, refY_div _ _ _ _ hE, refZ_div _ _ hE]

/-- TEOREMA 5 (Equivalencia Principal):
    Fuera de t² + 4 = 0 y E(u) = 0, el sistema de 2 pliegues AL6ab5a7a (Q₁ = P₁)
    equivale exactamente a t = T(u)/E(u) y octic5a7a(u) = 0. -/
theorem al6ab5a7a_system_iff_octic (c s x0 y0 x2 y2 α β γ t u : K)
    (hE : E_den c s u ≠ 0) (hz : refZ t ≠ 0) :
    (incAL5a c s x0 y0 0 1 t u = 0 ∧ incAL7 c s x0 y0 x2 y2 α β γ t u = 0) ↔
    (t = T_num c s x0 y0 u / E_den c s u ∧ octic5a7a c s x0 y0 x2 y2 α β γ u = 0) := by
  have heq1 : incAL5a c s x0 y0 0 1 t u = 0 ↔ t = T_num c s x0 y0 u / E_den c s u := by
    rw [eq_AL5a_focus_factor, mul_eq_zero]
    constructor
    · intro h
      have hsub : E_den c s u * t - T_num c s x0 y0 u = 0 := h.resolve_left hz
      have hmul : t * E_den c s u = T_num c s x0 y0 u := by
        have := sub_eq_zero.mp hsub
        calc t * E_den c s u = E_den c s u * t := by ring
          _ = T_num c s x0 y0 u := this
      exact (eq_div_iff hE).mpr hmul
    · intro ht
      right
      rw [ht, mul_div_cancel₀ _ hE, sub_self]
  constructor
  · rintro ⟨h1, h2⟩
    have ht : t = T_num c s x0 y0 u / E_den c s u := heq1.mp h1
    refine ⟨ht, ?_⟩
    rw [← octic5a7a_eq_incAL7 c s x0 y0 x2 y2 α β γ u hE, ← ht, h2, mul_zero]
  · rintro ⟨ht, ho⟩
    refine ⟨heq1.mpr ht, ?_⟩
    have hmul : E_den c s u ^ 3 * incAL7 c s x0 y0 x2 y2 α β γ t u = 0 := by
      rw [ht, octic5a7a_eq_incAL7 c s x0 y0 x2 y2 α β γ u hE, ho]
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hE)

end FieldSection

end Origametry41.AL6ab5a7aOctic

end

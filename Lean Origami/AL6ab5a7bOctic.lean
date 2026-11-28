module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Reducción Cerrada de AL6ab5a7b (Q₁ = P₁) a una Óctica 5-Lineal y Desacople Birracional en η
Formalización en Lean 4 + Mathlib (cero `sorry`).

Demuestra:
  1. `octic5a7b_eq_lin`: la óctica cerrada H(u) de AL6ab5a7b (Q₁ = P₁) es
     homogéneamente lineal en el vector 5D (α, β, γ, p, q).
  2. `octic5a7bHom_hom` y `octic5a7b_leading_coeff`: H(u) es homogénea de grado 8
     con coeficiente líder α·(s² - c²) + 2·c·s·β.
  3. `octic5a7b_parallel_p0_decoupled` y `octic5a7b_parallel_neg_u`: para s = 0,
     p₀ = -4·(-4·c·(1 + y₀))³ (independiente de los 4 parámetros lineales y de x₀)
     y H(u) es invariante bajo (x₀, x₂, β, γ, u) ↦ (-x₀, -x₂, -β, -γ, -u).
  4. `eta_param_fwd` / `eta_param_bwd`: parametrización birracional 1-a-1 de
     -4·D³ = a₀·λ⁴ mediante η = D / (d₀·λ) con -4·d₀³ = a₀.
  5. `al6ab5a7b_system_iff_octic`: equivalencia exacta sobre cualquier cuerpo K.
-/

@[expose] public section

namespace Origametry41.AL6ab5a7bOctic

section CommRingSection

variable {R : Type*} [CommRing R]

-- ============================================================================
-- 1. Reflexiones e incidencias AL5a y AL7b
-- ============================================================================

def refX (x y v : R) : R := (4 - v ^ 2) * x + 4 * v * y + v ^ 3
def refY (x y v : R) : R := 4 * v * x + (v ^ 2 - 4) * y - 2 * v ^ 2
def refZ (v : R) : R := v ^ 2 + 4

def dualU (α β t : R) : R := α * (4 - t ^ 2) + 4 * β * t
def dualV (α β t : R) : R := β * (t ^ 2 - 4) + 4 * α * t
def dualW (α β γ t : R) : R := α * t ^ 3 + (γ - 2 * β) * t ^ 2 + 4 * γ

def globalX (c s x0 _y0 x2 y2 u : R) : R :=
  (c ^ 2 + s ^ 2) * x0 * refZ u + c * refX x2 y2 u - s * refY x2 y2 u
def globalY (c s _x0 y0 x2 y2 u : R) : R :=
  (c ^ 2 + s ^ 2) * y0 * refZ u + s * refX x2 y2 u + c * refY x2 y2 u
def globalZ (c s u : R) : R := (c ^ 2 + s ^ 2) * refZ u

/-- Incidencia AL5a: Ref_{a(t)}(Q₁) pertenece al pliegue b(u). -/
def incAL5a (c s x0 y0 x y t u : R) : R :=
  let ug := 2 * c * u + 4 * s
  let vg := 2 * s * u - 4 * c
  let wg := -u ^ 2 - ug * x0 - vg * y0
  ug * refX x y t + vg * refY x y t + wg * refZ t

/-- Incidencia invertida AL7b: Ref_{b(u)}(Q₂) pertenece a Ref_{a(t)}(M). -/
def incAL7Rev (c s x0 y0 x2 y2 α β γ t u : R) : R :=
  dualU α β t * globalX c s x0 y0 x2 y2 u +
  dualV α β t * globalY c s x0 y0 x2 y2 u +
  dualW α β γ t * globalZ c s u

def E_den (c s u : R) : R := 2 * c * u + 4 * s
def T_num (c s x0 y0 u : R) : R :=
  u ^ 2 + (2 * c * x0 + 2 * s * (1 + y0)) * u + (4 * s * x0 - 4 * c * (1 + y0))

theorem eq_AL5a_focus_factor (c s x0 y0 t u : R) :
    incAL5a c s x0 y0 0 1 t u = refZ t * (E_den c s u * t - T_num c s x0 y0 u) := by
  unfold incAL5a refX refY refZ E_den T_num
  ring

-- ============================================================================
-- 2. Óctica cerrada y representación homogéneamente 5-lineal en (α, β, γ, p, q)
-- ============================================================================

def dualU_sc (α β T E : R) : R := (α * (4 * E ^ 2 - T ^ 2) + 4 * β * T * E) * E
def dualV_sc (α β T E : R) : R := (β * (T ^ 2 - 4 * E ^ 2) + 4 * α * T * E) * E
def dualW_sc (α β γ T E : R) : R := α * T ^ 3 + (γ - 2 * β) * T ^ 2 * E + 4 * γ * E ^ 3

def octic5a7bStep (c s x0 y0 x2 y2 α β γ T E u : R) : R :=
  dualU_sc α β T E * globalX c s x0 y0 x2 y2 u +
  dualV_sc α β T E * globalY c s x0 y0 x2 y2 u +
  dualW_sc α β γ T E * globalZ c s u

def octic5a7bLinStep (c s x0 y0 α β γ p q T E u : R) : R :=
  let Asc := (4 * E ^ 2 - T ^ 2) * (4 - u ^ 2) + 16 * u * T * E
  let Bsc := 4 * T * E * (4 - u ^ 2) - 4 * u * (4 * E ^ 2 - T ^ 2)
  let gx0 := (c ^ 2 + s ^ 2) * x0 * refZ u + c * u ^ 3 + 2 * s * u ^ 2
  let gy0 := (c ^ 2 + s ^ 2) * y0 * refZ u + s * u ^ 3 - 2 * c * u ^ 2
  E * ((c * Asc + s * Bsc) * p + (c * Bsc - s * Asc) * q) +
  dualU_sc α β T E * gx0 +
  dualV_sc α β T E * gy0 +
  dualW_sc α β γ T E * globalZ c s u

def octic5a7b (c s x0 y0 x2 y2 α β γ u : R) : R :=
  octic5a7bStep c s x0 y0 x2 y2 α β γ (T_num c s x0 y0 u) (E_den c s u) u

def octic5a7bLin (c s x0 y0 α β γ p q u : R) : R :=
  octic5a7bLinStep c s x0 y0 α β γ p q (T_num c s x0 y0 u) (E_den c s u) u

theorem octic5a7bStep_eq_lin (c s x0 y0 x2 y2 α β γ T E u : R) :
    octic5a7bStep c s x0 y0 x2 y2 α β γ T E u =
    octic5a7bLinStep c s x0 y0 α β γ (α * x2 + β * y2) (β * x2 - α * y2) T E u := by
  unfold octic5a7bStep octic5a7bLinStep globalX globalY globalZ
         dualU_sc dualV_sc dualW_sc refX refY refZ
  ring

/-- TEOREMA 1: La óctica cerrada de AL6ab5a7b (Q₁ = P₁) es homogéneamente lineal
    en el vector 5D (α, β, γ, p, q). -/
theorem octic5a7b_eq_lin (c s x0 y0 x2 y2 α β γ u : R) :
    octic5a7b c s x0 y0 x2 y2 α β γ u =
    octic5a7bLin c s x0 y0 α β γ (α * x2 + β * y2) (β * x2 - α * y2) u :=
  octic5a7bStep_eq_lin c s x0 y0 x2 y2 α β γ (T_num c s x0 y0 u) (E_den c s u) u

-- ============================================================================
-- 3. Homogeneidad de grado 8, coeficiente líder, término constante y simetría u ↦ -u
-- ============================================================================

def E_denHom (c s u w : R) : R := 2 * c * u + 4 * s * w
def T_numHom (c s x0 y0 u w : R) : R :=
  u ^ 2 + (2 * c * x0 + 2 * s * (1 + y0)) * u * w + (4 * s * x0 - 4 * c * (1 + y0)) * w ^ 2

def refXHom (x y u w : R) : R := (4 * w ^ 2 - u ^ 2) * x * w + 4 * u * y * w ^ 2 + u ^ 3
def refYHom (x y u w : R) : R := 4 * u * x * w ^ 2 + (u ^ 2 - 4 * w ^ 2) * y * w - 2 * u ^ 2 * w
def refZHom (u w : R) : R := u ^ 2 + 4 * w ^ 2

def globalXHom (c s x0 _y0 x2 y2 u w : R) : R :=
  (c ^ 2 + s ^ 2) * x0 * refZHom u w * w + c * refXHom x2 y2 u w - s * refYHom x2 y2 u w
def globalYHom (c s _x0 y0 x2 y2 u w : R) : R :=
  (c ^ 2 + s ^ 2) * y0 * refZHom u w * w + s * refXHom x2 y2 u w + c * refYHom x2 y2 u w
def globalZHom (c s u w : R) : R := (c ^ 2 + s ^ 2) * refZHom u w

def dualU_scHom (α β T E w : R) : R := (α * (4 * E ^ 2 * w ^ 2 - T ^ 2) + 4 * β * T * E * w) * E
def dualV_scHom (α β T E w : R) : R := (β * (T ^ 2 - 4 * E ^ 2 * w ^ 2) + 4 * α * T * E * w) * E
def dualW_scHom (α β γ T E w : R) : R :=
  α * T ^ 3 + (γ - 2 * β) * T ^ 2 * E * w + 4 * γ * E ^ 3 * w ^ 3

def octic5a7bHom (c s x0 y0 x2 y2 α β γ u w : R) : R :=
  let E := E_denHom c s u w
  let T := T_numHom c s x0 y0 u w
  dualU_scHom α β T E w * globalXHom c s x0 y0 x2 y2 u w +
  dualV_scHom α β T E w * globalYHom c s x0 y0 x2 y2 u w +
  dualW_scHom α β γ T E w * globalZHom c s u w

theorem octic5a7bHom_dehom (c s x0 y0 x2 y2 α β γ u : R) :
    octic5a7bHom c s x0 y0 x2 y2 α β γ u 1 = octic5a7b c s x0 y0 x2 y2 α β γ u := by
  unfold octic5a7bHom octic5a7b octic5a7bStep globalXHom globalYHom globalZHom
         refXHom refYHom refZHom dualU_scHom dualV_scHom dualW_scHom E_denHom T_numHom
         globalX globalY globalZ refX refY refZ dualU_sc dualV_sc dualW_sc E_den T_num
  ring

/-- TEOREMA 2: Homogeneidad exacta de grado 8 en (u, w). -/
theorem octic5a7bHom_hom (c s x0 y0 x2 y2 α β γ u w lam : R) :
    octic5a7bHom c s x0 y0 x2 y2 α β γ (lam * u) (lam * w) =
    lam ^ 8 * octic5a7bHom c s x0 y0 x2 y2 α β γ u w := by
  have hE : E_denHom c s (lam * u) (lam * w) = lam * E_denHom c s u w := by
    unfold E_denHom; ring
  have hT : T_numHom c s x0 y0 (lam * u) (lam * w) = lam ^ 2 * T_numHom c s x0 y0 u w := by
    unfold T_numHom; ring
  have hX : globalXHom c s x0 y0 x2 y2 (lam * u) (lam * w) =
      lam ^ 3 * globalXHom c s x0 y0 x2 y2 u w := by
    unfold globalXHom refXHom refYHom refZHom; ring
  have hY : globalYHom c s x0 y0 x2 y2 (lam * u) (lam * w) =
      lam ^ 3 * globalYHom c s x0 y0 x2 y2 u w := by
    unfold globalYHom refXHom refYHom refZHom; ring
  have hZ : globalZHom c s (lam * u) (lam * w) = lam ^ 2 * globalZHom c s u w := by
    unfold globalZHom refZHom; ring
  have hU : ∀ T E : R, dualU_scHom α β (lam ^ 2 * T) (lam * E) (lam * w) =
      lam ^ 5 * dualU_scHom α β T E w := fun T E => by unfold dualU_scHom; ring
  have hV : ∀ T E : R, dualV_scHom α β (lam ^ 2 * T) (lam * E) (lam * w) =
      lam ^ 5 * dualV_scHom α β T E w := fun T E => by unfold dualV_scHom; ring
  have hW : ∀ T E : R, dualW_scHom α β γ (lam ^ 2 * T) (lam * E) (lam * w) =
      lam ^ 6 * dualW_scHom α β γ T E w := fun T E => by unfold dualW_scHom; ring
  simp only [octic5a7bHom]
  rw [hE, hT, hX, hY, hZ, hU, hV, hW]
  ring

/-- Coeficiente líder (u⁸) exacto: α·(s² - c²) + 2·c·s·β. -/
theorem octic5a7b_leading_coeff (c s x0 y0 x2 y2 α β γ : R) :
    octic5a7bHom c s x0 y0 x2 y2 α β γ 1 0 = α * (s ^ 2 - c ^ 2) + 2 * c * s * β := by
  unfold octic5a7bHom globalXHom globalYHom globalZHom refXHom refYHom refZHom
         dualU_scHom dualV_scHom dualW_scHom E_denHom T_numHom
  ring

/-- En directrices paralelas (s = 0), el término constante (u⁰) es 4·c²·α·(-4·c·(1 + y₀))³. -/
theorem octic5a7b_parallel_at_zero (c x0 y0 x2 y2 α β γ : R) :
    octic5a7b c 0 x0 y0 x2 y2 α β γ 0 = 4 * c ^ 2 * α * (-4 * c * (1 + y0)) ^ 3 := by
  unfold octic5a7b octic5a7bStep globalX globalY globalZ
         dualU_sc dualV_sc dualW_sc refX refY refZ E_den T_num
  ring

/-- TEOREMA 3 (Simetría u ↦ -u para s = 0):
    Invariancia exacta bajo (x₀, x₂, β, γ, u) ↦ (-x₀, -x₂, -β, -γ, -u). -/
theorem octic5a7b_parallel_neg_u (c x0 y0 x2 y2 α β γ u : R) :
    octic5a7b c 0 (-x0) y0 (-x2) y2 α (-β) (-γ) (-u) =
    octic5a7b c 0 x0 y0 x2 y2 α β γ u := by
  have hE : E_den c 0 (-u) = -E_den c 0 u := by unfold E_den; ring
  have hT : T_num c 0 (-x0) y0 (-u) = T_num c 0 x0 y0 u := by unfold T_num; ring
  have hX : globalX c 0 (-x0) y0 (-x2) y2 (-u) = -globalX c 0 x0 y0 x2 y2 u := by
    unfold globalX refX refY refZ; ring
  have hY : globalY c 0 (-x0) y0 (-x2) y2 (-u) = globalY c 0 x0 y0 x2 y2 u := by
    unfold globalY refX refY refZ; ring
  have hZ : globalZ c 0 (-u) = globalZ c 0 u := by unfold globalZ refZ; ring
  have hU : ∀ T E : R, dualU_sc α (-β) T (-E) = -dualU_sc α β T E := fun T E => by
    unfold dualU_sc; ring
  have hV : ∀ T E : R, dualV_sc α (-β) T (-E) = dualV_sc α β T E := fun T E => by
    unfold dualV_sc; ring
  have hW : ∀ T E : R, dualW_sc α (-β) (-γ) T (-E) = dualW_sc α β γ T E := fun T E => by
    unfold dualW_sc; ring
  simp only [octic5a7b, octic5a7bStep]
  rw [hE, hT, hX, hY, hZ, hU, hV, hW]
  ring

end CommRingSection

section FieldSection

variable {K : Type*} [Field K]

/-- TEOREMA 4 (Desacople Cúbico para s = 0):
    El término constante mónico p₀ = H(0)/[u⁸]H es exactamente -4·(-4·c·(1 + y₀))³,
    independiente de (α, β, γ, x₂, y₂, x₀). -/
theorem octic5a7b_parallel_p0_decoupled (c x0 y0 x2 y2 α β γ : K)
    (hc : c ≠ 0) (hα : α ≠ 0) :
    octic5a7b c 0 x0 y0 x2 y2 α β γ 0 / octic5a7bHom c 0 x0 y0 x2 y2 α β γ 1 0 =
    -4 * (-4 * c * (1 + y0)) ^ 3 := by
  rw [octic5a7b_parallel_at_zero, octic5a7b_leading_coeff]
  have hlc : α * (0 ^ 2 - c ^ 2) + 2 * c * 0 * β = -(c ^ 2 * α) := by ring
  rw [hlc]
  have hne : -(c ^ 2 * α) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hc) hα)
  rw [div_eq_iff hne]
  ring

/-- TEOREMA 5a (Parametrización birracional en η, ida):
    Fijada una raíz cúbica d₀ con -4·d₀³ = a₀ ≠ 0, toda solución (D, λ) con λ ≠ 0
    de -4·D³ = a₀·λ⁴ determina un único η = D/(d₀·λ) tal que λ = η³ y D = d₀·η⁴. -/
theorem eta_param_fwd (a0 d0 D lam : K)
    (h2 : (2 : K) ≠ 0) (ha0 : a0 ≠ 0) (hlam : lam ≠ 0)
    (hd0 : -4 * d0 ^ 3 = a0) (hD : -4 * D ^ 3 = a0 * lam ^ 4) :
    let eta := D / (d0 * lam)
    eta ^ 3 = lam ∧ d0 * eta ^ 4 = D := by
  have hd0_ne : d0 ≠ 0 := by
    intro h; rw [h] at hd0; apply ha0; rw [← hd0]; ring
  have hd0lam : d0 * lam ≠ 0 := mul_ne_zero hd0_ne hlam
  have hm4 : (-4 : K) ≠ 0 :=
    neg_ne_zero.mpr (by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2)
  have heta3 : (D / (d0 * lam)) ^ 3 = lam := by
    rw [div_pow, div_eq_iff (pow_ne_zero 3 hd0lam)]
    have hmul : (-4 : K) * (D ^ 3 - lam * (d0 * lam) ^ 3) = 0 := by
      calc (-4 : K) * (D ^ 3 - lam * (d0 * lam) ^ 3)
          = (-4 * D ^ 3) - (-4 * d0 ^ 3) * lam ^ 4 := by ring
        _ = (a0 * lam ^ 4) - a0 * lam ^ 4 := by rw [hD, hd0]
        _ = 0 := by ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hm4)
  refine ⟨heta3, ?_⟩
  calc d0 * (D / (d0 * lam)) ^ 4
      = d0 * ((D / (d0 * lam)) ^ 3 * (D / (d0 * lam))) := by ring
    _ = d0 * (lam * (D / (d0 * lam))) := by rw [heta3]
    _ = (d0 * lam) * (D / (d0 * lam)) := by ring
    _ = D := mul_div_cancel₀ D hd0lam

/-- TEOREMA 5b (Parametrización birracional en η, vuelta). -/
theorem eta_param_bwd (a0 d0 eta : K) (hd0 : -4 * d0 ^ 3 = a0) :
    -4 * (d0 * eta ^ 4) ^ 3 = a0 * (eta ^ 3) ^ 4 := by
  calc -4 * (d0 * eta ^ 4) ^ 3
      = (-4 * d0 ^ 3) * (eta ^ 3) ^ 4 := by ring
    _ = a0 * (eta ^ 3) ^ 4 := by rw [hd0]

theorem dualU_div (α β T E : K) (hE : E ≠ 0) :
    E ^ 3 * dualU α β (T / E) = dualU_sc α β T E := by
  unfold dualU dualU_sc
  have h1 : E * (T / E) = T := mul_div_cancel₀ T hE
  calc E ^ 3 * (α * (4 - (T / E) ^ 2) + 4 * β * (T / E))
      = (α * (4 * E ^ 2 - (E * (T / E)) ^ 2) + 4 * β * (E * (T / E)) * E) * E := by ring
    _ = (α * (4 * E ^ 2 - T ^ 2) + 4 * β * T * E) * E := by rw [h1]

theorem dualV_div (α β T E : K) (hE : E ≠ 0) :
    E ^ 3 * dualV α β (T / E) = dualV_sc α β T E := by
  unfold dualV dualV_sc
  have h1 : E * (T / E) = T := mul_div_cancel₀ T hE
  calc E ^ 3 * (β * ((T / E) ^ 2 - 4) + 4 * α * (T / E))
      = (β * ((E * (T / E)) ^ 2 - 4 * E ^ 2) + 4 * α * (E * (T / E)) * E) * E := by ring
    _ = (β * (T ^ 2 - 4 * E ^ 2) + 4 * α * T * E) * E := by rw [h1]

theorem dualW_div (α β γ T E : K) (hE : E ≠ 0) :
    E ^ 3 * dualW α β γ (T / E) = dualW_sc α β γ T E := by
  unfold dualW dualW_sc
  have h1 : E * (T / E) = T := mul_div_cancel₀ T hE
  calc E ^ 3 * (α * (T / E) ^ 3 + (γ - 2 * β) * (T / E) ^ 2 + 4 * γ)
      = α * (E * (T / E)) ^ 3 + (γ - 2 * β) * (E * (T / E)) ^ 2 * E + 4 * γ * E ^ 3 := by ring
    _ = α * T ^ 3 + (γ - 2 * β) * T ^ 2 * E + 4 * γ * E ^ 3 := by rw [h1]

theorem octic5a7b_eq_incAL7Rev (c s x0 y0 x2 y2 α β γ u : K)
    (hE : E_den c s u ≠ 0) :
    E_den c s u ^ 3 * incAL7Rev c s x0 y0 x2 y2 α β γ (T_num c s x0 y0 u / E_den c s u) u =
    octic5a7b c s x0 y0 x2 y2 α β γ u := by
  unfold incAL7Rev octic5a7b octic5a7bStep
  calc E_den c s u ^ 3 *
        (dualU α β (T_num c s x0 y0 u / E_den c s u) * globalX c s x0 y0 x2 y2 u +
         dualV α β (T_num c s x0 y0 u / E_den c s u) * globalY c s x0 y0 x2 y2 u +
         dualW α β γ (T_num c s x0 y0 u / E_den c s u) * globalZ c s u)
      = (E_den c s u ^ 3 * dualU α β (T_num c s x0 y0 u / E_den c s u)) * globalX c s x0 y0 x2 y2 u +
        (E_den c s u ^ 3 * dualV α β (T_num c s x0 y0 u / E_den c s u)) * globalY c s x0 y0 x2 y2 u +
        (E_den c s u ^ 3 * dualW α β γ (T_num c s x0 y0 u / E_den c s u)) * globalZ c s u := by ring
    _ = dualU_sc α β (T_num c s x0 y0 u) (E_den c s u) * globalX c s x0 y0 x2 y2 u +
        dualV_sc α β (T_num c s x0 y0 u) (E_den c s u) * globalY c s x0 y0 x2 y2 u +
        dualW_sc α β γ (T_num c s x0 y0 u) (E_den c s u) * globalZ c s u := by
          rw [dualU_div _ _ _ _ hE, dualV_div _ _ _ _ hE, dualW_div _ _ _ _ _ hE]

/-- TEOREMA 6 (Equivalencia Principal):
    Fuera de t² + 4 = 0 y E(u) = 0, el sistema de 2 pliegues AL6ab5a7b (Q₁ = P₁)
    equivale exactamente a t = T(u)/E(u) y octic5a7b(u) = 0. -/
theorem al6ab5a7b_system_iff_octic (c s x0 y0 x2 y2 α β γ t u : K)
    (hE : E_den c s u ≠ 0) (hz : refZ t ≠ 0) :
    (incAL5a c s x0 y0 0 1 t u = 0 ∧ incAL7Rev c s x0 y0 x2 y2 α β γ t u = 0) ↔
    (t = T_num c s x0 y0 u / E_den c s u ∧ octic5a7b c s x0 y0 x2 y2 α β γ u = 0) := by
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
    rw [← octic5a7b_eq_incAL7Rev c s x0 y0 x2 y2 α β γ u hE, ← ht, h2, mul_zero]
  · rintro ⟨ht, ho⟩
    refine ⟨heq1.mpr ht, ?_⟩
    have hmul : E_den c s u ^ 3 * incAL7Rev c s x0 y0 x2 y2 α β γ t u = 0 := by
      rw [ht, octic5a7b_eq_incAL7Rev c s x0 y0 x2 y2 α β γ u hE, ho]
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hE)

end FieldSection

end Origametry41.AL6ab5a7bOctic

end

module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Formalización inicial para Open Problem 4.1 (Origametry, Cap. 4)
Módulo en Lean 4 + Mathlib (cero `sorry`): usa `Nat.factorial` (`n !`) para
las cotas de Galois y `GaussianInt` (`ℤ√(-1)`) para los puntos circulares del infinito.
-/

@[expose] public section

open Nat

namespace Origametry41

-- ============================================================================
-- 1. OBSTRUCCIÓN DE GALOIS: COTA DE ÓRDENES Y TORRES DE 2-PLIEGUES
-- ============================================================================

/-- Si |A_n| = n!/2 divide a |S_d| = d! (es decir, n! ∣ 2 * d!) con n ≥ 5,
    entonces necesariamente n ≤ d. -/
theorem galois_order_bound (n d : Nat) (hn : n ≥ 5) (hdiv : n ! ∣ 2 * d !) :
    n ≤ d := by
  if hle : n ≤ d then
    exact hle
  else
    have hgt : d < n := by omega
    have hpos : 0 < 2 * d ! := Nat.mul_pos (by decide) (Nat.factorial_pos d)
    have hle_dvd : n ! ≤ 2 * d ! := Nat.le_of_dvd hpos hdiv
    cases n with
    | zero => omega
    | succ k =>
      have hdk : d ≤ k := by omega
      have hmono : d ! ≤ k ! := Nat.factorial_le hdk
      have h2d : 2 * d ! ≤ 2 * k ! := Nat.mul_le_mul_left 2 hmono
      have hk_ge : 3 ≤ k + 1 := by omega
      have h3 : 3 * k ! ≤ (k + 1) * k ! := Nat.mul_le_mul_right (k !) hk_ge
      have hfk : 0 < k ! := Nat.factorial_pos k
      have hfn : (k + 1)! = (k + 1) * k ! := Nat.factorial_succ k
      rw [hfn] at hle_dvd
      omega

/-- Cota superior por torre finita: si todo paso elemental de 2-fold origami
    tiene complejidad d ≤ D_max y el grupo simple A_n (n ≥ 5) aparece como
    subcociente de algún paso de la torre (vía Jordan–Hölder), entonces n ≤ D_max. -/
theorem tower_degree_bound
    (n D_max : Nat) (steps : List Nat)
    (hn : n ≥ 5)
    (hsteps : ∀ d ∈ steps, d ≤ D_max)
    (hJH : ∃ d ∈ steps, n ! ∣ 2 * d !) :
    n ≤ D_max := by
  cases hJH with
  | intro d hd =>
    cases hd with
    | intro hmem hdiv =>
      have hnd : n ≤ d := galois_order_bound n d hn hdiv
      have hdD : d ≤ D_max := hsteps d hmem
      omega

-- ============================================================================
-- 2. BARRERA n = 7 DE AL6ab8: PUNTOS CIRCULARES DEL INFINITO EN Z[i]
-- ============================================================================

/-- Cúbica proyectiva de la Ec. (2.3) de Origametry (lugar geométrico de P_2 = (a, b)
    al plegar P_1 = (0, 1) sobre L_1 : y = -1). -/
def al6LocusHom (a b : Int) (x y z : GaussianInt) : GaussianInt :=
  let ga : GaussianInt := (a : GaussianInt)
  let gb : GaussianInt := (b : GaussianInt)
  let g2 : GaussianInt := (2 : GaussianInt)
  (y + gb * z) * (y - gb * z) * (y - gb * z)
    + (x * x - ga * ga * (z * z)) * (y - gb * z)
    + g2 * z * (x - ga * z) * (x - ga * z)

/-- Toda cúbica de AL6 pasa por el punto circular I = [1 : i : 0]. -/
theorem al6_passes_through_I (a b : Int) :
    al6LocusHom a b ⟨1, 0⟩ ⟨0, 1⟩ ⟨0, 0⟩ = ⟨0, 0⟩ := by
  ext <;> simp [al6LocusHom]

/-- Toda cúbica de AL6 pasa por el punto circular J = [1 : -i : 0]. -/
theorem al6_passes_through_J (a b : Int) :
    al6LocusHom a b ⟨1, 0⟩ ⟨0, -1⟩ ⟨0, 0⟩ = ⟨0, 0⟩ := by
  ext <;> simp [al6LocusHom]

-- ============================================================================
-- 3. GEOMETRÍA DUAL DE AL6ab9 (CANDIDATO DE GRADO n = 8)
-- ============================================================================
/-- Denominador de la reflexión respecto al pliegue a(t) : 2tx - 4y - t^2 = 0. -/
def D (t : Int) : Int := t * t + 4

/-- Forma afín del pliegue a(t) evaluada en (x, y). -/
def creaseVal (t x y : Int) : Int := 2 * t * x - 4 * y - t * t

/-- Numeradores de la reflexión (x', y') = (refX / D t, refY / D t). -/
def refX (t x y : Int) : Int := D t * x - t * creaseVal t x y
def refY (t x y : Int) : Int := D t * y + 2 * creaseVal t x y

/-- El foco P_1 = (0, 1) se refleja exactamente en (t, -1) sobre la directriz y = -1. -/
theorem focus_maps_to_directrix (t : Int) :
    refX t 0 1 = t * D t ∧ refY t 0 1 = -D t := by
  unfold refX refY creaseVal D
  constructor <;> ring

/-- La forma afín del pliegue cambia de signo bajo la reflexión. -/
theorem creaseVal_ref (t x y : Int) :
    2 * t * refX t x y - 4 * refY t x y - D t * (t * t) = -(D t * creaseVal t x y) := by
  unfold refX refY creaseVal D
  ring

/-- La reflexión respecto al pliegue a(t) es involutiva (versión homogénea en D t). -/
theorem reflection_involutive (t x y : Int) :
    D t * refX t x y - t * (2 * t * refX t x y - 4 * refY t x y - D t * (t * t)) = D t * D t * x ∧
    D t * refY t x y + 2 * (2 * t * refX t x y - 4 * refY t x y - D t * (t * t)) = D t * D t * y := by
  unfold refX refY creaseVal D
  constructor <;> ring

/-- Coordenadas duales homogéneas [U(t) : V(t) : W(t)] de la recta Ref_{a(t)}(M_1). -/
def dualU (α β t : Int) : Int := -α * (t * t) + 4 * β * t + 4 * α
def dualV (α β t : Int) : Int := β * (t * t) + 4 * α * t - 4 * β
def dualW (α β γ t : Int) : Int := α * (t * t * t) + (γ - 2 * β) * (t * t) + 4 * γ

/-- Ecuación exacta de la recta reflejada: α x' + β y' + γ = 0 ⇔ U x + V y + W = 0. -/
theorem reflected_line_eq (α β γ t x y : Int) :
    α * refX t x y + β * refY t x y + γ * D t =
    dualU α β t * x + dualV α β t * y + dualW α β γ t := by
  unfold refX refY creaseVal D dualU dualV dualW
  ring

-- Formas lineales y ecuación implícita de la cúbica dual C_1* (sin suponer α^2 + β^2 = 1)
def normSq (α β : Int) : Int := α * α + β * β
def formP (α β U V : Int) : Int := α * U - β * V
def formQ (α β U V : Int) : Int := β * U + α * V
def formL (α β γ U V W : Int) : Int :=
  normSq α β * W - α * formQ α β U V - γ * formP α β U V
def formM (α β γ U V : Int) : Int :=
  (γ - β) * formQ α β U V - 2 * α * formP α β U V

def dualCubic (α β γ U V W : Int) : Int :=
  formQ α β U V * (formL α β γ U V W * formL α β γ U V W - formM α β γ U V * formM α β γ U V)
  + 2 * formP α β U V * formM α β γ U V * formL α β γ U V W

def factorK (α β γ t : Int) : Int :=
  normSq α β * (α * (t * t) + 2 * (γ - β) * t - 4 * α)

theorem eval_formP (α β t : Int) :
    formP α β (dualU α β t) (dualV α β t) = normSq α β * (4 - t * t) := by
  unfold formP dualU dualV normSq
  ring

theorem eval_formQ (α β t : Int) :
    formQ α β (dualU α β t) (dualV α β t) = normSq α β * (4 * t) := by
  unfold formQ dualU dualV normSq
  ring

theorem eval_formL (α β γ t : Int) :
    formL α β γ (dualU α β t) (dualV α β t) (dualW α β γ t) = t * factorK α β γ t := by
  unfold formL
  rw [eval_formP, eval_formQ]
  unfold dualW factorK
  ring

theorem eval_formM (α β γ t : Int) :
    formM α β γ (dualU α β t) (dualV α β t) = 2 * factorK α β γ t := by
  unfold formM
  rw [eval_formP, eval_formQ]
  unfold factorK
  ring

/-- TEOREMA PRINCIPAL DE AL6ab9: toda recta reflejada [U(t) : V(t) : W(t)]
    satisface la cúbica dual implícita Q(L^2 - M^2) + 2PML = 0. -/
theorem dual_cubic_vanishes (α β γ t : Int) :
    dualCubic α β γ (dualU α β t) (dualV α β t) (dualW α β γ t) = 0 := by
  unfold dualCubic
  rw [eval_formP, eval_formQ, eval_formL, eval_formM]
  ring

/-- La recta del infinito [0 : 0 : 1] pertenece a toda cúbica dual C_1*. -/
theorem dual_cubic_at_infinity (α β γ : Int) :
    dualCubic α β γ 0 0 1 = 0 := by
  simp [dualCubic, formP, formQ, formL, formM]

/-- Expansión de primer orden en [0 : 0 : 1]: demuestra que [0 : 0 : 1] es un
    punto suave (cuando α^2 + β^2 ≠ 0) con recta tangente β U + α V = 0.
    En consecuencia, si M_1 ∦ M_2, C_1* y C_2* se cortan con multiplicidad 1 en
    [0 : 0 : 1], dejando 3*3 - 1 = 8 soluciones afines. -/
theorem dual_cubic_tangent_at_infinity (α β γ U V ε : Int) :
    ∃ R : Int,
      dualCubic α β γ (ε * U) (ε * V) 1 =
      ε * (normSq α β * normSq α β * formQ α β U V) + ε * ε * R := by
  refine ⟨formQ α β U V * (ε * ((α * formQ α β U V + γ * formP α β U V) ^ 2
      - formM α β γ U V ^ 2) - 2 * normSq α β * (α * formQ α β U V + γ * formP α β U V))
    + 2 * formP α β U V * formM α β γ U V
      * (normSq α β - ε * (α * formQ α β U V + γ * formP α β U V)), ?_⟩
  unfold dualCubic formL formM formP formQ normSq
  ring

/-- El punto donde L = 0 y M = 0 es el nodo racional de la cúbica dual. -/
theorem dual_cubic_node (α β γ U V W : Int)
    (hL : formL α β γ U V W = 0) (hM : formM α β γ U V = 0) :
    dualCubic α β γ U V W = 0 := by
  simp [dualCubic, hL, hM]

end Origametry41

end

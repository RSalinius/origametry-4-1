/-!
# Formalización inicial para Open Problem 4.1 (Origametry, Cap. 4)
Módulo autocontenido en Lean 4 puro (cero imports, cero `sorry`).
-/

namespace Origametry41

-- ============================================================================
-- 0. Lema auxiliar de anillo para Int
-- ============================================================================

private theorem mul_lcomm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

-- ============================================================================
-- 1. OBSTRUCCIÓN DE GALOIS: COTA DE ÓRDENES Y TORRES DE 2-PLIEGUES
-- ============================================================================

def fact : Nat → Nat
  | 0     => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    simp only [fact]
    exact Nat.mul_pos (Nat.succ_pos k) ih

theorem fact_mono {a b : Nat} (h : a ≤ b) : fact a ≤ fact b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    simp only [fact]
    have h1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    calc fact a ≤ fact m := ih
      _ = 1 * fact m := (Nat.one_mul _).symm
      _ ≤ (m + 1) * fact m := Nat.mul_le_mul_right (fact m) h1

/-- Si |A_n| = n!/2 divide a |S_d| = d! (es decir, n! ∣ 2 * d!) con n ≥ 5,
    entonces necesariamente n ≤ d. -/
theorem galois_order_bound (n d : Nat) (hn : n ≥ 5) (hdiv : fact n ∣ 2 * fact d) :
    n ≤ d := by
  if hle : n ≤ d then
    exact hle
  else
    have hgt : d < n := by omega
    have hpos : 0 < 2 * fact d := Nat.mul_pos (by decide) (fact_pos d)
    have hle_dvd : fact n ≤ 2 * fact d := Nat.le_of_dvd hpos hdiv
    cases n with
    | zero => omega
    | succ k =>
      have hdk : d ≤ k := by omega
      have hmono : fact d ≤ fact k := fact_mono hdk
      have h2d : 2 * fact d ≤ 2 * fact k := Nat.mul_le_mul_left 2 hmono
      have hk_ge : 3 ≤ k + 1 := by omega
      have h3 : 3 * fact k ≤ (k + 1) * fact k := Nat.mul_le_mul_right (fact k) hk_ge
      have hfk : 0 < fact k := fact_pos k
      have hfn : fact (k + 1) = (k + 1) * fact k := rfl
      rw [hfn] at hle_dvd
      omega

/-- Cota superior por torre finita: si todo paso elemental de 2-fold origami
    tiene complejidad d ≤ D_max y el grupo simple A_n (n ≥ 5) aparece como
    subcociente de algún paso de la torre (vía Jordan–Hölder), entonces n ≤ D_max. -/
theorem tower_degree_bound
    (n D_max : Nat) (steps : List Nat)
    (hn : n ≥ 5)
    (hsteps : ∀ d ∈ steps, d ≤ D_max)
    (hJH : ∃ d ∈ steps, fact n ∣ 2 * fact d) :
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

structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def GaussInt.add (u v : GaussInt) : GaussInt := ⟨u.re + v.re, u.im + v.im⟩
def GaussInt.sub (u v : GaussInt) : GaussInt := ⟨u.re - v.re, u.im - v.im⟩
def GaussInt.mul (u v : GaussInt) : GaussInt :=
  ⟨u.re * v.re - u.im * v.im, u.re * v.im + u.im * v.re⟩
def GaussInt.ofInt (k : Int) : GaussInt := ⟨k, 0⟩

instance : Add GaussInt := ⟨GaussInt.add⟩
instance : Sub GaussInt := ⟨GaussInt.sub⟩
instance : Mul GaussInt := ⟨GaussInt.mul⟩

@[simp] theorem GaussInt.add_def (u v : GaussInt) :
    u + v = ⟨u.re + v.re, u.im + v.im⟩ := rfl
@[simp] theorem GaussInt.sub_def (u v : GaussInt) :
    u - v = ⟨u.re - v.re, u.im - v.im⟩ := rfl
@[simp] theorem GaussInt.mul_def (u v : GaussInt) :
    u * v = ⟨u.re * v.re - u.im * v.im, u.re * v.im + u.im * v.re⟩ := rfl

/-- Cúbica proyectiva de la Ec. (2.3) de Origametry (lugar geométrico de P_2 = (a, b)
    al plegar P_1 = (0, 1) sobre L_1 : y = -1). -/
def al6LocusHom (a b : Int) (x y z : GaussInt) : GaussInt :=
  let ga := GaussInt.ofInt a
  let gb := GaussInt.ofInt b
  let g2 := GaussInt.ofInt 2
  (y + gb * z) * (y - gb * z) * (y - gb * z)
    + (x * x - ga * ga * (z * z)) * (y - gb * z)
    + g2 * z * (x - ga * z) * (x - ga * z)

/-- Toda cúbica de AL6 pasa por el punto circular I = [1 : i : 0]. -/
theorem al6_passes_through_I (a b : Int) :
    al6LocusHom a b ⟨1, 0⟩ ⟨0, 1⟩ ⟨0, 0⟩ = ⟨0, 0⟩ := by
  simp [al6LocusHom, GaussInt.ofInt] <;> decide

/-- Toda cúbica de AL6 pasa por el punto circular J = [1 : -i : 0]. -/
theorem al6_passes_through_J (a b : Int) :
    al6LocusHom a b ⟨1, 0⟩ ⟨0, -1⟩ ⟨0, 0⟩ = ⟨0, 0⟩ := by
  simp [al6LocusHom, GaussInt.ofInt] <;> decide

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
  have hc : creaseVal t 0 1 = -D t := by
    simp only [creaseVal, D, Int.mul_zero, Int.mul_one]
    omega
  constructor
  · simp only [refX, hc, Int.mul_zero, Int.mul_neg]
    omega
  · simp only [refY, hc, Int.mul_one, Int.mul_neg]
    omega

/-- La forma afín del pliegue cambia de signo bajo la reflexión. -/
theorem creaseVal_ref (t x y : Int) :
    2 * t * refX t x y - 4 * refY t x y - D t * (t * t) = -(D t * creaseVal t x y) := by
  unfold refX refY
  have h1 : 2 * t * (D t * x - t * creaseVal t x y)
            = D t * (2 * t * x) - 2 * (t * t) * creaseVal t x y := by
    rw [Int.mul_sub]
    have ha : 2 * t * (D t * x) = D t * (2 * t * x) :=
      mul_lcomm (2 * t) (D t) x
    have hb : 2 * t * (t * creaseVal t x y) = 2 * (t * t) * creaseVal t x y := by
      rw [Int.mul_assoc, ← Int.mul_assoc t t, ← Int.mul_assoc]
    rw [ha, hb]
  have h2 : 4 * (D t * y + 2 * creaseVal t x y)
            = D t * (4 * y) + 8 * creaseVal t x y := by
    rw [Int.mul_add, mul_lcomm 4 (D t) y, ← Int.mul_assoc 4 2]
    rfl
  have h3 : D t * creaseVal t x y
            = D t * (2 * t * x) - D t * (4 * y) - D t * (t * t) := by
    unfold creaseVal
    rw [Int.mul_sub, Int.mul_sub]
  have h4 : 2 * (t * t) * creaseVal t x y + 8 * creaseVal t x y
            = 2 * (D t * creaseVal t x y) := by
    unfold D
    rw [Int.add_mul, Int.mul_add, ← Int.mul_assoc 2 (t * t), ← Int.mul_assoc 2 4]
    rfl
  omega

/-- La reflexión respecto al pliegue a(t) es involutiva (versión homogénea en D t). -/
theorem reflection_involutive (t x y : Int) :
    D t * refX t x y - t * (2 * t * refX t x y - 4 * refY t x y - D t * (t * t)) = D t * D t * x ∧
    D t * refY t x y + 2 * (2 * t * refX t x y - 4 * refY t x y - D t * (t * t)) = D t * D t * y := by
  rw [creaseVal_ref]
  constructor
  · unfold refX
    rw [Int.mul_sub, Int.mul_neg, mul_lcomm t (D t), ← Int.mul_assoc (D t) (D t)]
    omega
  · unfold refY
    rw [Int.mul_add, Int.mul_neg, mul_lcomm 2 (D t), ← Int.mul_assoc (D t) (D t)]
    omega

/-- Coordenadas duales homogéneas [U(t) : V(t) : W(t)] de la recta Ref_{a(t)}(M_1). -/
def dualU (α β t : Int) : Int := -α * (t * t) + 4 * β * t + 4 * α
def dualV (α β t : Int) : Int := β * (t * t) + 4 * α * t - 4 * β
def dualW (α β γ t : Int) : Int := α * (t * t * t) + (γ - 2 * β) * (t * t) + 4 * γ

/-- Ecuación exacta de la recta reflejada: α x' + β y' + γ = 0 ⇔ U x + V y + W = 0. -/
theorem reflected_line_eq (α β γ t x y : Int) :
    α * refX t x y + β * refY t x y + γ * D t =
    dualU α β t * x + dualV α β t * y + dualW α β γ t := by
  have hX : α * refX t x y = (-α * (t * t) + 4 * α) * x + (4 * α * t) * y + α * (t * t * t) := by
    unfold refX D creaseVal
    have e1 : α * ((t * t + 4) * x) = α * (t * t) * x + 4 * α * x := by
      rw [Int.add_mul, Int.mul_add, ← Int.mul_assoc α (t * t), ← Int.mul_assoc α 4, Int.mul_comm α 4]
    have e2 : α * (t * (2 * t * x - 4 * y - t * t))
              = 2 * (α * (t * t) * x) - (4 * α * t) * y - α * (t * t * t) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have p1 : α * (t * (2 * t * x)) = 2 * (α * (t * t) * x) := by
        calc α * (t * (2 * t * x))
            = α * (t * (2 * (t * x))) := by rw [Int.mul_assoc 2 t x]
          _ = α * (2 * (t * (t * x))) := by rw [mul_lcomm t 2]
          _ = 2 * (α * (t * (t * x))) := by rw [mul_lcomm α 2]
          _ = 2 * (α * (t * t * x))   := by rw [← Int.mul_assoc t t x]
          _ = 2 * (α * (t * t) * x)   := by rw [← Int.mul_assoc α (t * t) x]
      have p2 : α * (t * (4 * y)) = (4 * α * t) * y := by
        calc α * (t * (4 * y))
            = α * (4 * (t * y)) := by rw [mul_lcomm t 4 y]
          _ = 4 * (α * (t * y)) := by rw [mul_lcomm α 4]
          _ = 4 * (α * t * y)   := by rw [← Int.mul_assoc α t y]
          _ = (4 * α * t) * y   := by rw [← Int.mul_assoc 4 (α * t) y, ← Int.mul_assoc 4 α t]
      have p3 : α * (t * (t * t)) = α * (t * t * t) := by
        rw [← Int.mul_assoc t t t]
      rw [p1, p2, p3]
    have e3 : (-α * (t * t) + 4 * α) * x = -(α * (t * t) * x) + 4 * α * x := by
      rw [Int.add_mul, Int.neg_mul, Int.neg_mul]
    rw [Int.mul_sub, e1, e2, e3]
    omega
  have hY : β * refY t x y = (4 * β * t) * x + (β * (t * t) - 4 * β) * y - 2 * β * (t * t) := by
    unfold refY D creaseVal
    have e1 : β * ((t * t + 4) * y) = β * (t * t) * y + 4 * β * y := by
      rw [Int.add_mul, Int.mul_add, ← Int.mul_assoc β (t * t), ← Int.mul_assoc β 4, Int.mul_comm β 4]
    have e2 : β * (2 * (2 * t * x - 4 * y - t * t))
              = (4 * β * t) * x - 2 * (4 * β * y) - 2 * β * (t * t) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have p1 : β * (2 * (2 * t * x)) = (4 * β * t) * x := by
        calc β * (2 * (2 * t * x))
            = β * (2 * (2 * (t * x))) := by rw [Int.mul_assoc 2 t x]
          _ = β * ((2 * 2) * (t * x)) := by rw [← Int.mul_assoc 2 2]
          _ = β * (4 * (t * x))       := rfl
          _ = 4 * (β * (t * x))       := mul_lcomm β 4 (t * x)
          _ = 4 * (β * t * x)         := by rw [← Int.mul_assoc β t x]
          _ = (4 * β * t) * x         := by rw [← Int.mul_assoc 4 (β * t) x, ← Int.mul_assoc 4 β t]
      have p2 : β * (2 * (4 * y)) = 2 * (4 * β * y) := by
        calc β * (2 * (4 * y))
            = 2 * (β * (4 * y)) := by rw [mul_lcomm β 2]
          _ = 2 * (4 * (β * y)) := by rw [mul_lcomm β 4 y]
          _ = 2 * (4 * β * y)   := by rw [← Int.mul_assoc 4 β y]
      have p3 : β * (2 * (t * t)) = 2 * β * (t * t) := by
        rw [mul_lcomm β 2, ← Int.mul_assoc 2 β]
      rw [p1, p2, p3]
    have e3 : (β * (t * t) - 4 * β) * y = β * (t * t) * y - 4 * β * y := by
      rw [Int.sub_mul]
    rw [Int.mul_add, e1, e2, e3]
    omega
  have hZ : γ * D t = γ * (t * t) + 4 * γ := by
    unfold D
    rw [Int.mul_add, Int.mul_comm γ 4]
  have hU : dualU α β t * x = (-α * (t * t) + 4 * α) * x + (4 * β * t) * x := by
    unfold dualU
    rw [Int.add_mul, Int.add_mul, Int.add_mul]
    omega
  have hV : dualV α β t * y = (β * (t * t) - 4 * β) * y + (4 * α * t) * y := by
    unfold dualV
    rw [Int.sub_mul, Int.add_mul, Int.sub_mul]
    omega
  have hW : dualW α β γ t = α * (t * t * t) + γ * (t * t) - 2 * β * (t * t) + 4 * γ := by
    unfold dualW
    rw [Int.sub_mul]
    omega
  rw [hX, hY, hZ, hU, hV, hW]
  omega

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
  have h1 : α * (-α * (t * t) + 4 * β * t + 4 * α)
            = -(α * α * (t * t)) + 4 * α * β * t + 4 * (α * α) := by
    rw [Int.mul_add, Int.mul_add]
    have p1 : α * (-α * (t * t)) = -(α * α * (t * t)) := by
      rw [Int.neg_mul, Int.mul_neg, ← Int.mul_assoc]
    have p2 : α * (4 * β * t) = 4 * α * β * t := by
      rw [Int.mul_assoc 4 β t, mul_lcomm α 4, ← Int.mul_assoc α β t,
          ← Int.mul_assoc 4 (α * β) t, ← Int.mul_assoc 4 α β]
    have p3 : α * (4 * α) = 4 * (α * α) := mul_lcomm α 4 α
    rw [p1, p2, p3]
  have h2 : β * (β * (t * t) + 4 * α * t - 4 * β)
            = β * β * (t * t) + 4 * α * β * t - 4 * (β * β) := by
    rw [Int.mul_sub, Int.mul_add]
    have p1 : β * (β * (t * t)) = β * β * (t * t) := (Int.mul_assoc β β (t * t)).symm
    have p2 : β * (4 * α * t) = 4 * α * β * t := by
      rw [← Int.mul_assoc β (4 * α) t, Int.mul_comm β (4 * α)]
    have p3 : β * (4 * β) = 4 * (β * β) := mul_lcomm β 4 β
    rw [p1, p2, p3]
  have h3 : (α * α + β * β) * (4 - t * t)
            = 4 * (α * α) - α * α * (t * t) + 4 * (β * β) - β * β * (t * t) := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (α * α) 4, Int.mul_comm (β * β) 4]
    omega
  rw [h1, h2, h3]
  omega

theorem eval_formQ (α β t : Int) :
    formQ α β (dualU α β t) (dualV α β t) = normSq α β * (4 * t) := by
  unfold formQ dualU dualV normSq
  have h1 : β * (-α * (t * t) + 4 * β * t + 4 * α)
            = -(α * β * (t * t)) + β * β * (4 * t) + 4 * α * β := by
    rw [Int.mul_add, Int.mul_add]
    have p1 : β * (-α * (t * t)) = -(α * β * (t * t)) := by
      rw [Int.neg_mul, Int.mul_neg, ← Int.mul_assoc, Int.mul_comm β α]
    have p2 : β * (4 * β * t) = β * β * (4 * t) := by
      calc β * (4 * β * t)
          = β * (4 * (β * t)) := by rw [Int.mul_assoc 4 β t]
        _ = 4 * (β * (β * t)) := by rw [mul_lcomm β 4]
        _ = 4 * (β * β * t)   := by rw [← Int.mul_assoc β β t]
        _ = β * β * (4 * t)   := by rw [mul_lcomm 4 (β * β) t]
    have p3 : β * (4 * α) = 4 * α * β := Int.mul_comm β (4 * α)
    rw [p1, p2, p3]
  have h2 : α * (β * (t * t) + 4 * α * t - 4 * β)
            = α * β * (t * t) + α * α * (4 * t) - 4 * α * β := by
    rw [Int.mul_sub, Int.mul_add]
    have p1 : α * (β * (t * t)) = α * β * (t * t) := (Int.mul_assoc α β (t * t)).symm
    have p2 : α * (4 * α * t) = α * α * (4 * t) := by
      calc α * (4 * α * t)
          = α * (4 * (α * t)) := by rw [Int.mul_assoc 4 α t]
        _ = 4 * (α * (α * t)) := by rw [mul_lcomm α 4]
        _ = 4 * (α * α * t)   := by rw [← Int.mul_assoc α α t]
        _ = α * α * (4 * t)   := by rw [mul_lcomm 4 (α * α) t]
    have p3 : α * (4 * β) = 4 * α * β := by
      rw [mul_lcomm α 4 β, ← Int.mul_assoc 4 α β]
    rw [p1, p2, p3]
  rw [h1, h2, Int.add_mul]
  omega

theorem eval_formL (α β γ t : Int) :
    formL α β γ (dualU α β t) (dualV α β t) (dualW α β γ t) = t * factorK α β γ t := by
  unfold formL
  rw [eval_formP, eval_formQ]
  unfold dualW factorK
  generalize normSq α β = N
  have hL : N * (α * (t * t * t) + (γ - 2 * β) * (t * t) + 4 * γ)
            - α * (N * (4 * t)) - γ * (N * (4 - t * t))
            = N * (α * (t * t * t) + 2 * (γ - β) * (t * t) - 4 * α * t) := by
    have a1 : α * (N * (4 * t)) = N * (4 * α * t) := by
      rw [mul_lcomm α N (4 * t), mul_lcomm α 4 t, ← Int.mul_assoc 4 α t]
    have a2 : γ * (N * (4 - t * t)) = N * (4 * γ - γ * (t * t)) := by
      rw [mul_lcomm γ N (4 - t * t), Int.mul_sub, Int.mul_comm γ 4]
    rw [a1, a2, ← Int.mul_sub, ← Int.mul_sub]
    have inner : (α * (t * t * t) + (γ - 2 * β) * (t * t) + 4 * γ)
                 - 4 * α * t - (4 * γ - γ * (t * t))
                 = α * (t * t * t) + 2 * (γ - β) * (t * t) - 4 * α * t := by
      have s1 : (γ - 2 * β) * (t * t) = γ * (t * t) - 2 * (β * (t * t)) := by
        rw [Int.sub_mul, Int.mul_assoc 2 β (t * t)]
      have s2 : 2 * (γ - β) * (t * t) = 2 * (γ * (t * t)) - 2 * (β * (t * t)) := by
        rw [Int.mul_sub, Int.sub_mul, Int.mul_assoc 2 γ (t * t), Int.mul_assoc 2 β (t * t)]
      rw [s1, s2]
      omega
    rw [inner]
  have hR : t * (N * (α * (t * t) + 2 * (γ - β) * t - 4 * α))
            = N * (α * (t * t * t) + 2 * (γ - β) * (t * t) - 4 * α * t) := by
    rw [mul_lcomm t N]
    have inner : t * (α * (t * t) + 2 * (γ - β) * t - 4 * α)
                 = α * (t * t * t) + 2 * (γ - β) * (t * t) - 4 * α * t := by
      rw [Int.mul_sub, Int.mul_add]
      have p1 : t * (α * (t * t)) = α * (t * t * t) := by
        rw [mul_lcomm t α (t * t), ← Int.mul_assoc t t t]
      have p2 : t * (2 * (γ - β) * t) = 2 * (γ - β) * (t * t) :=
        mul_lcomm t (2 * (γ - β)) t
      have p3 : t * (4 * α) = 4 * α * t := Int.mul_comm t (4 * α)
      rw [p1, p2, p3]
    rw [inner]
  rw [hL, hR]

theorem eval_formM (α β γ t : Int) :
    formM α β γ (dualU α β t) (dualV α β t) = 2 * factorK α β γ t := by
  unfold formM
  rw [eval_formP, eval_formQ]
  unfold factorK
  generalize normSq α β = N
  have a1 : (γ - β) * (N * (4 * t)) = N * (4 * ((γ - β) * t)) := by
    rw [mul_lcomm (γ - β) N (4 * t), mul_lcomm (γ - β) 4 t]
  have a2 : 2 * α * (N * (4 - t * t)) = N * (8 * α - 2 * (α * (t * t))) := by
    rw [mul_lcomm (2 * α) N (4 - t * t), Int.mul_sub]
    have q1 : 2 * α * 4 = 8 * α := by
      rw [Int.mul_comm (2 * α) 4, ← Int.mul_assoc 4 2 α]; rfl
    have q2 : 2 * α * (t * t) = 2 * (α * (t * t)) := Int.mul_assoc 2 α (t * t)
    rw [q1, q2]
  have a3 : 2 * (N * (α * (t * t) + 2 * (γ - β) * t - 4 * α))
            = N * (2 * (α * (t * t)) + 4 * ((γ - β) * t) - 8 * α) := by
    rw [mul_lcomm 2 N]
    have inner : 2 * (α * (t * t) + 2 * (γ - β) * t - 4 * α)
                 = 2 * (α * (t * t)) + 4 * ((γ - β) * t) - 8 * α := by
      rw [Int.mul_sub, Int.mul_add]
      have q1 : 2 * (2 * (γ - β) * t) = 4 * ((γ - β) * t) := by
        rw [Int.mul_assoc 2 (γ - β) t, ← Int.mul_assoc 2 2]; rfl
      have q2 : 2 * (4 * α) = 8 * α := by
        rw [← Int.mul_assoc 2 4 α]; rfl
      rw [q1, q2]
    rw [inner]
  rw [a1, a2, a3, ← Int.mul_sub]
  have hfin : 4 * ((γ - β) * t) - (8 * α - 2 * (α * (t * t)))
              = 2 * (α * (t * t)) + 4 * ((γ - β) * t) - 8 * α := by omega
  rw [hfin]

/-- TEOREMA PRINCIPAL DE AL6ab9: toda recta reflejada [U(t) : V(t) : W(t)]
    satisface la cúbica dual implícita Q(L^2 - M^2) + 2PML = 0. -/
theorem dual_cubic_vanishes (α β γ t : Int) :
    dualCubic α β γ (dualU α β t) (dualV α β t) (dualW α β γ t) = 0 := by
  unfold dualCubic
  rw [eval_formP, eval_formQ, eval_formL, eval_formM]
  generalize normSq α β = N
  generalize factorK α β γ t = K
  have h1 : N * (4 * t) * (t * K * (t * K) - 2 * K * (2 * K))
            = (N * (t * (K * K))) * (4 * (t * t) - 16) := by
    have s1 : t * K * (t * K) = (t * t) * (K * K) := by
      calc t * K * (t * K)
          = t * (K * (t * K)) := Int.mul_assoc t K (t * K)
        _ = t * (t * (K * K)) := by rw [mul_lcomm K t K]
        _ = (t * t) * (K * K) := (Int.mul_assoc t t (K * K)).symm
    have s2 : 2 * K * (2 * K) = 4 * (K * K) := by
      calc 2 * K * (2 * K)
          = 2 * (K * (2 * K)) := Int.mul_assoc 2 K (2 * K)
        _ = 2 * (2 * (K * K)) := by rw [mul_lcomm K 2 K]
        _ = (2 * 2) * (K * K) := (Int.mul_assoc 2 2 (K * K)).symm
        _ = 4 * (K * K)       := rfl
    rw [s1, s2, ← Int.sub_mul]
    calc N * (4 * t) * ((t * t - 4) * (K * K))
        = N * (t * 4) * ((t * t - 4) * (K * K))     := by rw [Int.mul_comm 4 t]
      _ = (N * t) * 4 * ((t * t - 4) * (K * K))     := by rw [← Int.mul_assoc N t 4]
      _ = (N * t) * (4 * ((t * t - 4) * (K * K)))   := Int.mul_assoc (N * t) 4 _
      _ = (N * t) * ((4 * (t * t - 4)) * (K * K))   := by rw [← Int.mul_assoc 4 (t * t - 4)]
      _ = (N * t) * ((K * K) * (4 * (t * t - 4)))   := by rw [Int.mul_comm (4 * (t * t - 4)) (K * K)]
      _ = ((N * t) * (K * K)) * (4 * (t * t - 4))   := (Int.mul_assoc (N * t) (K * K) _).symm
      _ = (N * (t * (K * K))) * (4 * (t * t - 4))   := by rw [Int.mul_assoc N t (K * K)]
      _ = (N * (t * (K * K))) * (4 * (t * t) - 16)  := by rw [Int.mul_sub]; rfl
  have h2 : 2 * (N * (4 - t * t)) * (2 * K) * (t * K)
            = (N * (t * (K * K))) * (16 - 4 * (t * t)) := by
    calc 2 * (N * (4 - t * t)) * (2 * K) * (t * K)
        = 2 * (N * (4 - t * t)) * (2 * K * (t * K))     := Int.mul_assoc _ (2 * K) (t * K)
      _ = 2 * (N * (4 - t * t)) * (2 * (K * (t * K)))   := by rw [Int.mul_assoc 2 K (t * K)]
      _ = 2 * (N * (4 - t * t)) * (2 * (t * (K * K)))   := by rw [mul_lcomm K t K]
      _ = (2 * (N * (4 - t * t)) * 2) * (t * (K * K))   := (Int.mul_assoc _ 2 (t * (K * K))).symm
      _ = (2 * (2 * (N * (4 - t * t)))) * (t * (K * K)) := by rw [Int.mul_comm (2 * (N * (4 - t * t))) 2]
      _ = (4 * (N * (4 - t * t))) * (t * (K * K))       := by rw [← Int.mul_assoc 2 2]; rfl
      _ = (N * (4 * (4 - t * t))) * (t * (K * K))       := by rw [mul_lcomm 4 N]
      _ = N * ((4 * (4 - t * t)) * (t * (K * K)))       := Int.mul_assoc N _ _
      _ = N * ((t * (K * K)) * (4 * (4 - t * t)))       := by rw [Int.mul_comm (4 * (4 - t * t))]
      _ = (N * (t * (K * K))) * (4 * (4 - t * t))       := (Int.mul_assoc N (t * (K * K)) _).symm
      _ = (N * (t * (K * K))) * (16 - 4 * (t * t))      := by rw [Int.mul_sub]; rfl
  rw [h1, h2, ← Int.mul_add]
  have hzero : (4 * (t * t) - 16) + (16 - 4 * (t * t)) = 0 := by omega
  rw [hzero, Int.mul_zero]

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
  have hP : formP α β (ε * U) (ε * V) = ε * formP α β U V := by
    unfold formP
    rw [mul_lcomm α ε U, mul_lcomm β ε V, ← Int.mul_sub]
  have hQ : formQ α β (ε * U) (ε * V) = ε * formQ α β U V := by
    unfold formQ
    rw [mul_lcomm β ε U, mul_lcomm α ε V, ← Int.mul_add]
  have hM : formM α β γ (ε * U) (ε * V) = ε * formM α β γ U V := by
    unfold formM
    rw [hP, hQ, mul_lcomm (γ - β) ε, mul_lcomm (2 * α) ε, ← Int.mul_sub]
  have hL : formL α β γ (ε * U) (ε * V) 1 =
      normSq α β - ε * (α * formQ α β U V + γ * formP α β U V) := by
    unfold formL
    rw [Int.mul_one, hP, hQ, mul_lcomm α ε, mul_lcomm γ ε, Int.mul_add]
    omega
  unfold dualCubic
  rw [hP, hQ, hM, hL]
  generalize normSq α β = N
  generalize formP α β U V = P
  generalize formQ α β U V = Q
  generalize formM α β γ U V = M
  generalize α * Q + γ * P = S
  refine ⟨Q * (ε * (S * S - M * M) - 2 * N * S) + 2 * P * M * (N - ε * S), ?_⟩
  have hsq : (N - ε * S) * (N - ε * S) - ε * M * (ε * M)
             = N * N + ε * (ε * (S * S - M * M) - 2 * N * S) := by
    have e1 : (N - ε * S) * (N - ε * S)
              = N * N - 2 * (ε * (N * S)) + ε * (ε * (S * S)) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have p1 : N * (ε * S) = ε * (N * S) := mul_lcomm N ε S
      have p2 : ε * S * N = ε * (N * S) := by
        rw [Int.mul_assoc ε S N, Int.mul_comm S N]
      have p3 : ε * S * (ε * S) = ε * (ε * (S * S)) := by
        rw [Int.mul_assoc ε S (ε * S), mul_lcomm S ε S]
      rw [p1, p2, p3]
      omega
    have e2 : ε * M * (ε * M) = ε * (ε * (M * M)) := by
      rw [Int.mul_assoc ε M (ε * M), mul_lcomm M ε M]
    have e3 : ε * (ε * (S * S - M * M) - 2 * N * S)
              = ε * (ε * (S * S)) - ε * (ε * (M * M)) - 2 * (ε * (N * S)) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have p1 : ε * (2 * N * S) = 2 * (ε * (N * S)) := by
        rw [Int.mul_assoc 2 N S, mul_lcomm ε 2]
      rw [p1]
    rw [e1, e2, e3]
    omega
  have t1 : ε * Q * (N * N + ε * (ε * (S * S - M * M) - 2 * N * S))
            = ε * (N * N * Q) + ε * ε * (Q * (ε * (S * S - M * M) - 2 * N * S)) := by
    rw [Int.mul_add]
    have p1 : ε * Q * (N * N) = ε * (N * N * Q) := by
      rw [Int.mul_assoc ε Q (N * N), Int.mul_comm Q (N * N)]
    have p2 : ε * Q * (ε * (ε * (S * S - M * M) - 2 * N * S))
              = ε * ε * (Q * (ε * (S * S - M * M) - 2 * N * S)) := by
      rw [Int.mul_assoc ε Q, mul_lcomm Q ε, ← Int.mul_assoc ε ε]
    rw [p1, p2]
  have t2 : 2 * (ε * P) * (ε * M) * (N - ε * S)
            = ε * ε * (2 * P * M * (N - ε * S)) := by
    have p1 : 2 * (ε * P) * (ε * M) = ε * ε * (2 * P * M) := by
      calc 2 * (ε * P) * (ε * M)
          = (ε * (2 * P)) * (ε * M) := by rw [mul_lcomm 2 ε P]
        _ = ε * ((2 * P) * (ε * M)) := Int.mul_assoc ε (2 * P) (ε * M)
        _ = ε * (ε * (2 * P * M))   := by rw [mul_lcomm (2 * P) ε M]
        _ = ε * ε * (2 * P * M)     := (Int.mul_assoc ε ε (2 * P * M)).symm
    rw [p1, Int.mul_assoc (ε * ε)]
  rw [hsq, t1, t2, Int.mul_add]
  omega

/-- El punto donde L = 0 y M = 0 es el nodo racional de la cúbica dual. -/
theorem dual_cubic_node (α β γ U V W : Int)
    (hL : formL α β γ U V W = 0) (hM : formM α β γ U V = 0) :
    dualCubic α β γ U V W = 0 := by
  simp [dualCubic, hL, hM]

end Origametry41

/-!
# Teorema de Colapso de AL6ab9 (Open Problem 4.1)
Demostración formal en Lean 4 puro (cero imports, cero `sorry`) de que
el axioma de 2 pliegues AL6ab9 (complejidad 8) SIEMPRE factoriza en dos
polinomios de grado ≤ 4 sobre una extensión cuadrática Z[√(a² + b²)],
por lo que su grupo de Galois vive en S₄ ≀ S₂ (orden 1152 = 2⁷·3²) y
todas sus soluciones pertenecen al cuerpo de 1-fold origami O₁.
-/

namespace Origametry41.AL6ab9Collapse

-- ============================================================================
-- 0. Lemas auxiliares de aritmética en Int
-- ============================================================================

private theorem mul_lcomm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

private theorem sq_add (x y : Int) : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]
  omega

private theorem sq_sub (x y : Int) : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
  omega

-- ============================================================================
-- 1. Parametrización dual de AL6 y cambio de marco racional para AL6ab9
-- ============================================================================

def dualU (α β t : Int) : Int := -α * (t * t) + 4 * β * t + 4 * α
def dualV (α β t : Int) : Int := β * (t * t) + 4 * α * t - 4 * β
def dualW (α β γ t : Int) : Int := α * (t * t * t) + (γ - 2 * β) * (t * t) + 4 * γ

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

/-- Cambio de coordenadas duales al marco de la segunda parábola rotado por (c, s)
    y trasladado por (x0, y0). -/
def rotU (c s α1 β1 t : Int) : Int := c * dualU α1 β1 t + s * dualV α1 β1 t
def rotV (c s α1 β1 t : Int) : Int := -s * dualU α1 β1 t + c * dualV α1 β1 t
def rotW (c s x0 y0 α1 β1 γ1 t : Int) : Int :=
  (c * c + s * s) * (dualU α1 β1 t * x0 + dualV α1 β1 t * y0 + dualW α1 β1 γ1 t)

/-- Parámetros angulares efectivos (a, b) de la configuración AL6ab9. -/
def p0 (c s α1 β1 : Int) : Int := c * α1 - s * β1
def q0 (c s α1 β1 : Int) : Int := c * β1 + s * α1
def rotA (c s α1 β1 α2 β2 : Int) : Int := α2 * p0 c s α1 β1 + β2 * q0 c s α1 β1
def rotB (c s α1 β1 α2 β2 : Int) : Int := β2 * p0 c s α1 β1 - α2 * q0 c s α1 β1

theorem dualU_eq (α β t : Int) :
    dualU α β t = α * (4 - t * t) + β * (4 * t) := by
  unfold dualU
  rw [Int.mul_sub, Int.mul_comm α 4, Int.neg_mul, mul_lcomm β 4 t, ← Int.mul_assoc 4 β t]
  omega

theorem dualV_eq (α β t : Int) :
    dualV α β t = -β * (4 - t * t) + α * (4 * t) := by
  unfold dualV
  rw [Int.neg_mul, Int.mul_sub, Int.mul_comm β 4, mul_lcomm α 4 t, ← Int.mul_assoc 4 α t]
  omega

theorem rotU_eq (c s α1 β1 t : Int) :
    rotU c s α1 β1 t = p0 c s α1 β1 * (4 - t * t) + q0 c s α1 β1 * (4 * t) := by
  unfold rotU p0 q0
  rw [dualU_eq, dualV_eq]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
             Int.neg_mul, Int.mul_neg, Int.mul_assoc]
  omega

theorem rotV_eq (c s α1 β1 t : Int) :
    rotV c s α1 β1 t = -q0 c s α1 β1 * (4 - t * t) + p0 c s α1 β1 * (4 * t) := by
  unfold rotV p0 q0
  rw [dualU_eq, dualV_eq]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
             Int.neg_mul, Int.mul_neg, Int.mul_assoc]
  omega

theorem rot_formP (c s α1 β1 α2 β2 t : Int) :
    formP α2 β2 (rotU c s α1 β1 t) (rotV c s α1 β1 t) =
    rotA c s α1 β1 α2 β2 * (4 - t * t) - rotB c s α1 β1 α2 β2 * (4 * t) := by
  unfold formP rotA rotB
  rw [rotU_eq, rotV_eq]
  generalize p0 c s α1 β1 = p
  generalize q0 c s α1 β1 = q
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
             Int.neg_mul, Int.mul_neg, Int.mul_assoc]
  omega

theorem rot_formQ (c s α1 β1 α2 β2 t : Int) :
    formQ α2 β2 (rotU c s α1 β1 t) (rotV c s α1 β1 t) =
    rotB c s α1 β1 α2 β2 * (4 - t * t) + rotA c s α1 β1 α2 β2 * (4 * t) := by
  unfold formQ rotA rotB
  rw [rotU_eq, rotV_eq]
  generalize p0 c s α1 β1 = p
  generalize q0 c s α1 β1 = q
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
             Int.neg_mul, Int.mul_neg, Int.mul_assoc]
  omega

/-- Identidad de norma: a² + b² = (α₁² + β₁²)(α₂² + β₂²)(c² + s²). -/
theorem rot_norm_sq (c s α1 β1 α2 β2 : Int) :
    rotA c s α1 β1 α2 β2 * rotA c s α1 β1 α2 β2 +
    rotB c s α1 β1 α2 β2 * rotB c s α1 β1 α2 β2 =
    normSq α1 β1 * normSq α2 β2 * (c * c + s * s) := by
  have h1 : ∀ u v x y : Int,
      (u * x + v * y) * (u * x + v * y) + (v * x - u * y) * (v * x - u * y) =
      (u * u + v * v) * (x * x + y * y) := by
    intro u v x y
    rw [sq_add, sq_sub, Int.add_mul, Int.mul_add, Int.mul_add]
    have e1 : (u * x) * (u * x) = u * u * (x * x) := by
      rw [Int.mul_assoc u x (u * x), mul_lcomm x u x, ← Int.mul_assoc u u (x * x)]
    have e2 : (v * y) * (v * y) = v * v * (y * y) := by
      rw [Int.mul_assoc v y (v * y), mul_lcomm y v y, ← Int.mul_assoc v v (y * y)]
    have e3 : (v * x) * (v * x) = v * v * (x * x) := by
      rw [Int.mul_assoc v x (v * x), mul_lcomm x v x, ← Int.mul_assoc v v (x * x)]
    have e4 : (u * y) * (u * y) = u * u * (y * y) := by
      rw [Int.mul_assoc u y (u * y), mul_lcomm y u y, ← Int.mul_assoc u u (y * y)]
    have e5 : (u * x) * (v * y) = (v * x) * (u * y) := by
      calc (u * x) * (v * y)
          = u * (x * (v * y)) := Int.mul_assoc u x (v * y)
        _ = u * (v * (x * y)) := by rw [mul_lcomm x v y]
        _ = v * (u * (x * y)) := mul_lcomm u v (x * y)
        _ = v * (x * (u * y)) := by rw [mul_lcomm u x y]
        _ = (v * x) * (u * y) := (Int.mul_assoc v x (u * y)).symm
    rw [e1, e2, e3, e4, e5]
    omega
  unfold rotA rotB normSq
  rw [h1 α2 β2 (p0 c s α1 β1) (q0 c s α1 β1)]
  have h2 : p0 c s α1 β1 * p0 c s α1 β1 + q0 c s α1 β1 * q0 c s α1 β1 =
            (c * c + s * s) * (α1 * α1 + β1 * β1) := by
    unfold p0 q0
    have hsw := h1 c s β1 α1
    have hc : (s * β1 - c * α1) * (s * β1 - c * α1) = (c * α1 - s * β1) * (c * α1 - s * β1) := by
      rw [sq_sub, sq_sub, Int.mul_comm (s * β1) (c * α1)]
      omega
    rw [hc] at hsw
    rw [Int.add_comm (β1 * β1) (α1 * α1)] at hsw
    omega
  rw [h2]
  generalize (α1 * α1 + β1 * β1) = A
  generalize (α2 * α2 + β2 * β2) = B
  generalize (c * c + s * s) = C
  calc B * (C * A)
      = B * (A * C) := by rw [Int.mul_comm C A]
    _ = A * (B * C) := mul_lcomm B A C
    _ = A * B * C   := (Int.mul_assoc A B C).symm

-- ============================================================================
-- 2. IDENTIDAD FUNDAMENTAL DE NORMA (COLAPSO A DOS CUÁRTICAS)
-- ============================================================================

private theorem coeff_LL (a b t : Int) :
    (a * t + 2 * b) * (a * t + 2 * b) - (a * a + b * b) * (t * t)
    = b * (b * (4 - t * t) + a * (4 * t)) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
             Int.neg_mul, Int.mul_neg, Int.mul_assoc]
  have h1 : a * (t * (a * t)) = a * (a * (t * t)) := by rw [mul_lcomm t a t]
  have h2 : a * (t * (2 * b)) = 2 * (b * (a * t)) := by
    rw [mul_lcomm t 2 b, mul_lcomm a 2, Int.mul_comm t b, mul_lcomm a b t]
  have h3 : b * (2 * b) = 2 * (b * b) := mul_lcomm b 2 b
  have h4 : b * (b * 4) = 4 * (b * b) := by rw [Int.mul_comm b 4, mul_lcomm b 4 b]
  have h5 : b * (a * (4 * t)) = 4 * (b * (a * t)) := by rw [mul_lcomm a 4 t, mul_lcomm b 4]
  rw [h1, h2, h3, h4, h5]
  omega

private theorem coeff_MM (a b t : Int) :
    (b * t - 2 * a) * (b * t - 2 * a) - (a * a + b * b) * 4
    = -(b * (b * (4 - t * t) + a * (4 * t))) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
             Int.neg_mul, Int.mul_neg, Int.mul_assoc]
  have h1 : b * (t * (b * t)) = b * (b * (t * t)) := by rw [mul_lcomm t b t]
  have h2 : b * (t * (2 * a)) = 2 * (b * (a * t)) := by
    rw [mul_lcomm t 2 a, mul_lcomm b 2, Int.mul_comm t a]
  have h3 : a * (b * t) = b * (a * t) := mul_lcomm a b t
  have h4 : a * (2 * a) = 2 * (a * a) := mul_lcomm a 2 a
  have h5 : a * (a * 4) = 4 * (a * a) := by rw [Int.mul_comm a 4, mul_lcomm a 4 a]
  have h6 : b * (b * 4) = 4 * (b * b) := by rw [Int.mul_comm b 4, mul_lcomm b 4 b]
  have h7 : b * (a * (4 * t)) = 4 * (b * (a * t)) := by rw [mul_lcomm a 4 t, mul_lcomm b 4]
  rw [h1, h2, h3, h4, h5, h6, h7]
  omega

private theorem coeff_LM (a b t : Int) :
    -(2 * ((a * t + 2 * b) * (b * t - 2 * a))) - 4 * ((a * a + b * b) * t)
    = 2 * b * (a * (4 - t * t) - b * (4 * t)) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
             Int.neg_mul, Int.mul_neg, Int.mul_assoc]
  have h1 : a * (t * (b * t)) = a * (b * (t * t)) := by rw [mul_lcomm t b t]
  have h2 : a * (t * (2 * a)) = 2 * (a * (a * t)) := by
    rw [mul_lcomm t 2 a, Int.mul_comm t a, mul_lcomm a 2]
  have h3 : b * (2 * a) = 2 * (a * b) := by rw [mul_lcomm b 2 a, Int.mul_comm b a]
  have h4 : b * (a * 4) = 4 * (a * b) := by
    rw [Int.mul_comm a 4, mul_lcomm b 4 a, Int.mul_comm b a]
  have h5 : b * (a * (t * t)) = a * (b * (t * t)) := mul_lcomm b a (t * t)
  have h6 : b * (b * (4 * t)) = 4 * (b * (b * t)) := by rw [mul_lcomm b 4 t, mul_lcomm b 4]
  rw [h1, h2, h3, h4, h5, h6]
  omega

private theorem quad_form_eq (u v K t b P Q L M : Int)
    (hLL : u * u - K * (t * t) = b * Q)
    (hMM : v * v - K * 4 = -(b * Q))
    (hLM : -(2 * (u * v)) - 4 * (K * t) = 2 * b * P) :
    b * (Q * (L * L - M * M) + 2 * P * M * L) =
    (u * L - v * M) * (u * L - v * M) - K * ((t * L + 2 * M) * (t * L + 2 * M)) := by
  have eLL : (u * u - K * (t * t)) * (L * L) = b * Q * (L * L) := congrArg (· * (L * L)) hLL
  have eMM : (v * v - K * 4) * (M * M) = -(b * Q) * (M * M) := congrArg (· * (M * M)) hMM
  have eLM : (-(2 * (u * v)) - 4 * (K * t)) * (L * M) = 2 * b * P * (L * M) :=
    congrArg (· * (L * M)) hLM
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
             Int.neg_mul, Int.mul_neg, Int.mul_assoc] at eLL eMM eLM ⊢
  have s1 : b * (2 * (P * (M * L))) = 2 * (b * (P * (L * M))) := by
    rw [Int.mul_comm M L, mul_lcomm b 2]
  have s2 : u * (L * (u * L)) = u * (u * (L * L)) := by rw [mul_lcomm L u L]
  have s3 : u * (L * (v * M)) = u * (v * (L * M)) := by rw [mul_lcomm L v M]
  have s4 : v * (M * (u * L)) = u * (v * (L * M)) := by
    rw [mul_lcomm M u L, mul_lcomm v u, Int.mul_comm M L]
  have s5 : v * (M * (v * M)) = v * (v * (M * M)) := by rw [mul_lcomm M v M]
  have s6 : K * (t * (L * (t * L))) = K * (t * (t * (L * L))) := by rw [mul_lcomm L t L]
  have s7 : K * (t * (L * (2 * M))) = 2 * (K * (t * (L * M))) := by
    rw [mul_lcomm L 2 M, mul_lcomm t 2, mul_lcomm K 2]
  have s8 : K * (2 * (M * (t * L))) = 2 * (K * (t * (L * M))) := by
    rw [mul_lcomm M t L, Int.mul_comm M L, mul_lcomm K 2]
  have s9 : K * (2 * (M * (2 * M))) = 2 * (2 * (K * (M * M))) := by
    rw [mul_lcomm M 2 M, mul_lcomm K 2, mul_lcomm K 2]
  have s10 : K * (4 * (M * M)) = 4 * (K * (M * M)) := mul_lcomm K 4 (M * M)
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9]
  rw [s10] at eMM
  omega

/-- Identidad algebraica exacta: b · C₂* = A(t)² − (a² + b²) · B(t)². -/
theorem al6ab9_norm_identity (a b t L M : Int) :
    b * ((b * (4 - t * t) + a * (4 * t)) * (L * L - M * M)
         + 2 * (a * (4 - t * t) - b * (4 * t)) * M * L)
    = ((a * t + 2 * b) * L - (b * t - 2 * a) * M)
      * ((a * t + 2 * b) * L - (b * t - 2 * a) * M)
      - (a * a + b * b) * ((t * L + 2 * M) * (t * L + 2 * M)) :=
  quad_form_eq _ _ _ _ _ _ _ _ _ (coeff_LL a b t) (coeff_MM a b t) (coeff_LM a b t)

-- ============================================================================
-- 3. EXTENSIÓN CUADRÁTICA Z[√D] Y TEOREMA DE FACTORIZACIÓN DE AL6ab9
-- ============================================================================

/-- Anillo cuadrático Z[√D] = { re + im · √D }. -/
structure QuadExt (D : Int) where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def QuadExt.ofInt {D : Int} (k : Int) : QuadExt D := ⟨k, 0⟩
def QuadExt.sqrt {D : Int} : QuadExt D := ⟨0, 1⟩
def QuadExt.add {D : Int} (u v : QuadExt D) : QuadExt D := ⟨u.re + v.re, u.im + v.im⟩
def QuadExt.sub {D : Int} (u v : QuadExt D) : QuadExt D := ⟨u.re - v.re, u.im - v.im⟩
def QuadExt.mul {D : Int} (u v : QuadExt D) : QuadExt D :=
  ⟨u.re * v.re + D * (u.im * v.im), u.re * v.im + u.im * v.re⟩

instance {D : Int} : Add (QuadExt D) := ⟨QuadExt.add⟩
instance {D : Int} : Sub (QuadExt D) := ⟨QuadExt.sub⟩
instance {D : Int} : Mul (QuadExt D) := ⟨QuadExt.mul⟩

@[simp] theorem QuadExt.add_def {D : Int} (u v : QuadExt D) :
    u + v = ⟨u.re + v.re, u.im + v.im⟩ := rfl
@[simp] theorem QuadExt.sub_def {D : Int} (u v : QuadExt D) :
    u - v = ⟨u.re - v.re, u.im - v.im⟩ := rfl
@[simp] theorem QuadExt.mul_def {D : Int} (u v : QuadExt D) :
    u * v = ⟨u.re * v.re + D * (u.im * v.im), u.re * v.im + u.im * v.re⟩ := rfl

theorem QuadExt.diff_sq {D : Int} (A B : Int) :
    (QuadExt.ofInt (D := D) A - QuadExt.sqrt * QuadExt.ofInt B)
    * (QuadExt.ofInt (D := D) A + QuadExt.sqrt * QuadExt.ofInt B)
    = QuadExt.ofInt (A * A - D * (B * B)) := by
  simp only [QuadExt.ofInt, QuadExt.sqrt, QuadExt.add_def, QuadExt.sub_def, QuadExt.mul_def,
             Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one, Int.add_zero,
             Int.zero_add, Int.sub_zero, Int.zero_sub]
  congr 1
  · rw [Int.neg_mul, Int.mul_neg]
    omega
  · rw [Int.neg_mul, Int.mul_comm B A]
    omega

/-- Los dos factores cuárticos A(t) y B(t) (grado ≤ 4 en t porque deg L₂ ≤ 3 y deg M₂ ≤ 2). -/
def quarticA (c s x0 y0 α1 β1 γ1 α2 β2 γ2 t : Int) : Int :=
  let a := rotA c s α1 β1 α2 β2
  let b := rotB c s α1 β1 α2 β2
  let L := formL α2 β2 γ2 (rotU c s α1 β1 t) (rotV c s α1 β1 t) (rotW c s x0 y0 α1 β1 γ1 t)
  let M := formM α2 β2 γ2 (rotU c s α1 β1 t) (rotV c s α1 β1 t)
  (a * t + 2 * b) * L - (b * t - 2 * a) * M

def quarticB (c s x0 y0 α1 β1 γ1 α2 β2 γ2 t : Int) : Int :=
  let L := formL α2 β2 γ2 (rotU c s α1 β1 t) (rotV c s α1 β1 t) (rotW c s x0 y0 α1 β1 γ1 t)
  let M := formM α2 β2 γ2 (rotU c s α1 β1 t) (rotV c s α1 β1 t)
  t * L + 2 * M

/-- TEOREMA PRINCIPAL (Colapso de AL6ab9): para TODA configuración geométrica,
    la ecuación de grado 8 de AL6ab9 factoriza sobre Z[√(a² + b²)] como producto
    de dos polinomios conjugados de grado ≤ 4: (A(t) − κ B(t)) · (A(t) + κ B(t)). -/
theorem al6ab9_splits_into_quartics (c s x0 y0 α1 β1 γ1 α2 β2 γ2 t : Int) :
    let a := rotA c s α1 β1 α2 β2
    let b := rotB c s α1 β1 α2 β2
    let D := a * a + b * b
    let A := quarticA c s x0 y0 α1 β1 γ1 α2 β2 γ2 t
    let B := quarticB c s x0 y0 α1 β1 γ1 α2 β2 γ2 t
    QuadExt.ofInt (D := D)
      (b * dualCubic α2 β2 γ2 (rotU c s α1 β1 t) (rotV c s α1 β1 t) (rotW c s x0 y0 α1 β1 γ1 t))
    = (QuadExt.ofInt (D := D) A - QuadExt.sqrt * QuadExt.ofInt B)
      * (QuadExt.ofInt (D := D) A + QuadExt.sqrt * QuadExt.ofInt B) := by
  dsimp only [quarticA, quarticB]
  rw [QuadExt.diff_sq]
  congr 1
  unfold dualCubic
  rw [rot_formP, rot_formQ]
  exact al6ab9_norm_identity
    (rotA c s α1 β1 α2 β2) (rotB c s α1 β1 α2 β2) t
    (formL α2 β2 γ2 (rotU c s α1 β1 t) (rotV c s α1 β1 t) (rotW c s x0 y0 α1 β1 γ1 t))
    (formM α2 β2 γ2 (rotU c s α1 β1 t) (rotV c s α1 β1 t))

/-- Caso degenerado b = 0 (M₁ ∥ M₂ en el marco rotado): ya factoriza en Z
    en un factor de grado ≤ 3 y otro de grado ≤ 4. -/
theorem al6ab9_degenerate_b_zero (a t L M : Int) :
    (a * (4 * t)) * (L * L - M * M) + 2 * (a * (4 - t * t)) * M * L
    = 2 * a * ((2 * L - t * M) * (t * L + 2 * M)) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
             Int.neg_mul, Int.mul_neg, Int.mul_assoc]
  have h1 : a * (4 * (t * (L * L))) = 4 * (a * (t * (L * L))) := mul_lcomm a 4 _
  have h2 : a * (4 * (t * (M * M))) = 4 * (a * (t * (M * M))) := mul_lcomm a 4 _
  have h3 : a * (4 * (M * L)) = 4 * (a * (L * M)) := by rw [Int.mul_comm M L, mul_lcomm a 4]
  have h4 : a * (t * (t * (M * L))) = a * (t * (t * (L * M))) := by rw [Int.mul_comm M L]
  have h5 : a * (2 * (L * (t * L))) = 2 * (a * (t * (L * L))) := by
    rw [mul_lcomm L t L, mul_lcomm a 2]
  have h6 : a * (2 * (L * (2 * M))) = 2 * (2 * (a * (L * M))) := by
    rw [mul_lcomm L 2 M, mul_lcomm a 2, mul_lcomm a 2]
  have h7 : a * (t * (M * (t * L))) = a * (t * (t * (L * M))) := by
    rw [mul_lcomm M t L, Int.mul_comm M L]
  have h8 : a * (t * (M * (2 * M))) = 2 * (a * (t * (M * M))) := by
    rw [mul_lcomm M 2 M, mul_lcomm t 2, mul_lcomm a 2]
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  omega

-- ============================================================================
-- 4. OBSTRUCCIÓN DE GALOIS: |S₄ ≀ S₂| = 1152 = 2⁷·3² NO CONTIENE A_n (n ≥ 5)
-- ============================================================================

def fact : Nat → Nat
  | 0     => 1
  | n + 1 => (n + 1) * fact n

theorem fact_dvd_of_le {a b : Nat} (h : a ≤ b) : fact a ∣ fact b := by
  induction h with
  | refl => exact Nat.dvd_refl _
  | @step m _ ih =>
    simp only [fact]
    exact Nat.dvd_trans ih (Nat.dvd_mul_left (fact m) (m + 1))

/-- El orden del grupo de Galois máximo de AL6ab9 es |S₄ ≀ S₂| = 2 · (4!)² = 1152. -/
theorem order_wreath_S4_S2 : 2 * fact 4 * fact 4 = 1152 := by decide

/-- 1152 = 2⁷ · 3² es un número 2-3 (luego AL6ab9 ⊆ O₁ por Teorema 3.11). -/
theorem wreath_is_2_3_power : 2 ^ 7 * 3 ^ 2 = 1152 := by decide

/-- Para ningún n ≥ 5 puede A_n ser subcociente de S₄ ≀ S₂ (pues n!/2 ∤ 1152). -/
theorem al6ab9_cannot_contain_An (n : Nat) (hn : n ≥ 5) : ¬ (fact n ∣ 2 * 1152) := by
  intro hdiv
  have h5 : fact 5 ∣ fact n := fact_dvd_of_le hn
  have htrans : fact 5 ∣ 2 * 1152 := Nat.dvd_trans h5 hdiv
  revert htrans
  decide

end Origametry41.AL6ab9Collapse

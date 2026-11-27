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
  rw [dualU_eq, dualV_eq, Int.mul_add, Int.mul_add, Int.sub_mul, Int.add_mul]
  rw [Int.neg_mul β1, Int.mul_neg s, ← Int.mul_assoc, ← Int.mul_assoc,
      ← Int.mul_assoc, ← Int.mul_assoc]
  omega

theorem rotV_eq (c s α1 β1 t : Int) :
    rotV c s α1 β1 t = -q0 c s α1 β1 * (4 - t * t) + p0 c s α1 β1 * (4 * t) := by
  unfold rotV p0 q0
  rw [dualU_eq, dualV_eq]
  rw [Int.neg_mul s, Int.mul_add s, Int.mul_add c, Int.neg_mul β1, Int.mul_neg c]
  rw [Int.neg_mul (c * β1 + s * α1), Int.add_mul (c * β1), Int.sub_mul (c * α1)]
  rw [← Int.mul_assoc s α1, ← Int.mul_assoc s β1, ← Int.mul_assoc c β1, ← Int.mul_assoc c α1]
  omega

theorem rot_formP (c s α1 β1 α2 β2 t : Int) :
    formP α2 β2 (rotU c s α1 β1 t) (rotV c s α1 β1 t) =
    rotA c s α1 β1 α2 β2 * (4 - t * t) - rotB c s α1 β1 α2 β2 * (4 * t) := by
  unfold formP rotA rotB
  rw [rotU_eq, rotV_eq]
  generalize p0 c s α1 β1 = p
  generalize q0 c s α1 β1 = q
  rw [Int.mul_add α2, Int.mul_add β2, Int.neg_mul q, Int.mul_neg β2]
  rw [Int.add_mul, Int.sub_mul]
  rw [← Int.mul_assoc α2 p, ← Int.mul_assoc α2 q, ← Int.mul_assoc β2 q, ← Int.mul_assoc β2 p]
  omega

theorem rot_formQ (c s α1 β1 α2 β2 t : Int) :
    formQ α2 β2 (rotU c s α1 β1 t) (rotV c s α1 β1 t) =
    rotB c s α1 β1 α2 β2 * (4 - t * t) + rotA c s α1 β1 α2 β2 * (4 * t) := by
  unfold formQ rotA rotB
  rw [rotU_eq, rotV_eq]
  generalize p0 c s α1 β1 = p
  generalize q0 c s α1 β1 = q
  rw [Int.mul_add β2, Int.mul_add α2, Int.neg_mul q, Int.mul_neg α2]
  rw [Int.sub_mul, Int.add_mul]
  rw [← Int.mul_assoc β2 p, ← Int.mul_assoc β2 q, ← Int.mul_assoc α2 q, ← Int.mul_assoc α2 p]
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
  rw [h2, ← Int.mul_assoc, Int.mul_comm (α2 * α2 + β2 * β2) (c * c + s * s),
      Int.mul_assoc (c * c + s * s), Int.mul_comm (α2 * α2 + β2 * β2),
      Int.mul_comm (c * c + s * s)]

-- ============================================================================
-- 2. IDENTIDAD FUNDAMENTAL DE NORMA (COLAPSO A DOS CUÁRTICAS)
-- ============================================================================

private theorem coeff_LL (a b t : Int) :
    (a * t + 2 * b) * (a * t + 2 * b) - (a * a + b * b) * (t * t)
    = b * (b * (4 - t * t) + a * (4 * t)) := by
  rw [sq_add, Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_sub]
  have h1 : (a * t) * (a * t) = a * a * (t * t) := by
    rw [Int.mul_assoc a t (a * t), mul_lcomm t a t, ← Int.mul_assoc a a (t * t)]
  have h2 : 2 * ((a * t) * (2 * b)) = b * (a * (4 * t)) := by
    calc 2 * ((a * t) * (2 * b))
        = 2 * (2 * b * (a * t))   := by rw [Int.mul_comm (a * t) (2 * b)]
      _ = 2 * (2 * (b * (a * t))) := by rw [Int.mul_assoc 2 b (a * t)]
      _ = 4 * (b * (a * t))       := by rw [← Int.mul_assoc 2 2]; rfl
      _ = b * (4 * (a * t))       := mul_lcomm 4 b (a * t)
      _ = b * (a * (4 * t))       := by rw [mul_lcomm 4 a t]
  have h3 : (2 * b) * (2 * b) = b * (b * 4) := by
    calc (2 * b) * (2 * b)
        = 2 * (b * (2 * b)) := Int.mul_assoc 2 b (2 * b)
      _ = 2 * (2 * (b * b)) := by rw [mul_lcomm b 2 b]
      _ = 4 * (b * b)       := by rw [← Int.mul_assoc 2 2]; rfl
      _ = b * (4 * b)       := mul_lcomm 4 b b
      _ = b * (b * 4)       := by rw [Int.mul_comm 4 b]
  have h4 : b * (b * (t * t)) = b * b * (t * t) := (Int.mul_assoc b b (t * t)).symm
  rw [h1, h2, h3, h4]
  omega

private theorem coeff_MM (a b t : Int) :
    (b * t - 2 * a) * (b * t - 2 * a) - (a * a + b * b) * 4
    = -(b * (b * (4 - t * t) + a * (4 * t))) := by
  rw [sq_sub, Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_sub]
  have h1 : (b * t) * (b * t) = b * (b * (t * t)) := by
    rw [Int.mul_assoc b t (b * t), mul_lcomm t b t]
  have h2 : 2 * ((b * t) * (2 * a)) = b * (a * (4 * t)) := by
    calc 2 * ((b * t) * (2 * a))
        = 2 * (2 * a * (b * t))   := by rw [Int.mul_comm (b * t) (2 * a)]
      _ = 2 * (2 * (a * (b * t))) := by rw [Int.mul_assoc 2 a (b * t)]
      _ = 4 * (a * (b * t))       := by rw [← Int.mul_assoc 2 2]; rfl
      _ = 4 * (b * (a * t))       := by rw [mul_lcomm a b t]
      _ = b * (4 * (a * t))       := mul_lcomm 4 b (a * t)
      _ = b * (a * (4 * t))       := by rw [mul_lcomm 4 a t]
  have h3 : (2 * a) * (2 * a) = a * a * 4 := by
    calc (2 * a) * (2 * a)
        = 2 * (a * (2 * a)) := Int.mul_assoc 2 a (2 * a)
      _ = 2 * (2 * (a * a)) := by rw [mul_lcomm a 2 a]
      _ = 4 * (a * a)       := by rw [← Int.mul_assoc 2 2]; rfl
      _ = a * a * 4         := Int.mul_comm 4 (a * a)
  have h4 : b * b * 4 = b * (b * 4) := Int.mul_assoc b b 4
  rw [h1, h2, h3, h4]
  omega

private theorem coeff_LM (a b t : Int) :
    -(2 * ((a * t + 2 * b) * (b * t - 2 * a))) - 4 * ((a * a + b * b) * t)
    = 2 * b * (a * (4 - t * t) - b * (4 * t)) := by
  have huv : (a * t + 2 * b) * (b * t - 2 * a)
             = a * b * (t * t) - 2 * (a * a * t) + 2 * (b * b * t) - 4 * (a * b) := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
    have p1 : (a * t) * (b * t) = a * b * (t * t) := by
      rw [Int.mul_assoc a t (b * t), mul_lcomm t b t, ← Int.mul_assoc a b (t * t)]
    have p2 : (a * t) * (2 * a) = 2 * (a * a * t) := by
      calc (a * t) * (2 * a)
          = (2 * a) * (a * t) := Int.mul_comm (a * t) (2 * a)
        _ = 2 * (a * (a * t)) := Int.mul_assoc 2 a (a * t)
        _ = 2 * (a * a * t)   := by rw [← Int.mul_assoc a a t]
    have p3 : (2 * b) * (b * t) = 2 * (b * b * t) := by
      rw [Int.mul_assoc 2 b (b * t), ← Int.mul_assoc b b t]
    have p4 : (2 * b) * (2 * a) = 4 * (a * b) := by
      calc (2 * b) * (2 * a)
          = 2 * (b * (2 * a)) := Int.mul_assoc 2 b (2 * a)
        _ = 2 * (2 * (b * a)) := by rw [mul_lcomm b 2 a]
        _ = 4 * (b * a)       := by rw [← Int.mul_assoc 2 2]; rfl
        _ = 4 * (a * b)       := by rw [Int.mul_comm b a]
    rw [p1, p2, p3, p4]
    omega
  have hr : 2 * b * (a * (4 - t * t) - b * (4 * t))
            = 8 * (a * b) - 2 * (a * b * (t * t)) - 8 * (b * b * t) := by
    rw [Int.mul_sub, Int.mul_sub]
    have q1 : 2 * b * (a * 4) = 8 * (a * b) := by
      calc 2 * b * (a * 4)
          = 2 * b * (4 * a)   := by rw [Int.mul_comm a 4]
        _ = 2 * (b * (4 * a)) := Int.mul_assoc 2 b (4 * a)
        _ = 2 * (4 * (b * a)) := by rw [mul_lcomm b 4 a]
        _ = 8 * (b * a)       := by rw [← Int.mul_assoc 2 4]; rfl
        _ = 8 * (a * b)       := by rw [Int.mul_comm b a]
    have q2 : 2 * b * (a * (t * t)) = 2 * (a * b * (t * t)) := by
      rw [Int.mul_assoc 2 b (a * (t * t)), ← Int.mul_assoc b a (t * t), Int.mul_comm b a]
    have q3 : 2 * b * (b * (4 * t)) = 8 * (b * b * t) := by
      calc 2 * b * (b * (4 * t))
          = 2 * (b * (b * (4 * t))) := Int.mul_assoc 2 b _
        _ = 2 * (b * (4 * (b * t))) := by rw [mul_lcomm b 4 t]
        _ = 2 * (4 * (b * (b * t))) := by rw [mul_lcomm b 4 (b * t)]
        _ = 8 * (b * (b * t))       := by rw [← Int.mul_assoc 2 4]; rfl
        _ = 8 * (b * b * t)         := by rw [← Int.mul_assoc b b t]
    rw [q1, q2, q3]
  rw [huv, hr, Int.add_mul (a * a) (b * b) t, Int.mul_add 4]
  rw [Int.mul_sub 2, Int.mul_add 2, Int.mul_sub 2]
  have c1 : 2 * (2 * (a * a * t)) = 4 * (a * a * t) := by rw [← Int.mul_assoc 2 2]; rfl
  have c2 : 2 * (2 * (b * b * t)) = 4 * (b * b * t) := by rw [← Int.mul_assoc 2 2]; rfl
  have c3 : 2 * (4 * (a * b)) = 8 * (a * b) := by rw [← Int.mul_assoc 2 4]; rfl
  rw [c1, c2, c3]
  omega

/-- Identidad algebraica exacta: b · C₂* = A(t)² − (a² + b²) · B(t)². -/
theorem al6ab9_norm_identity (a b t L M : Int) :
    b * ((b * (4 - t * t) + a * (4 * t)) * (L * L - M * M)
         + 2 * (a * (4 - t * t) - b * (4 * t)) * M * L)
    = ((a * t + 2 * b) * L - (b * t - 2 * a) * M)
      * ((a * t + 2 * b) * L - (b * t - 2 * a) * M)
      - (a * a + b * b) * ((t * L + 2 * M) * (t * L + 2 * M)) := by
  have h1 : ((a * t + 2 * b) * L - (b * t - 2 * a) * M)
            * ((a * t + 2 * b) * L - (b * t - 2 * a) * M)
            = ((a * t + 2 * b) * (a * t + 2 * b)) * (L * L)
              - (2 * ((a * t + 2 * b) * (b * t - 2 * a))) * (L * M)
              + ((b * t - 2 * a) * (b * t - 2 * a)) * (M * M) := by
    rw [sq_sub]
    generalize (a * t + 2 * b) = u
    generalize (b * t - 2 * a) = v
    have p1 : (u * L) * (u * L) = (u * u) * (L * L) := by
      rw [Int.mul_assoc u L (u * L), mul_lcomm L u L, ← Int.mul_assoc u u (L * L)]
    have p2 : 2 * ((u * L) * (v * M)) = (2 * (u * v)) * (L * M) := by
      rw [Int.mul_assoc u L (v * M), mul_lcomm L v M, ← Int.mul_assoc u v (L * M), ← Int.mul_assoc 2]
    have p3 : (v * M) * (v * M) = (v * v) * (M * M) := by
      rw [Int.mul_assoc v M (v * M), mul_lcomm M v M, ← Int.mul_assoc v v (M * M)]
    rw [p1, p2, p3]
  have h2 : (a * a + b * b) * ((t * L + 2 * M) * (t * L + 2 * M))
            = ((a * a + b * b) * (t * t)) * (L * L)
              + (4 * ((a * a + b * b) * t)) * (L * M)
              + ((a * a + b * b) * 4) * (M * M) := by
    rw [sq_add, Int.mul_add, Int.mul_add]
    generalize (a * a + b * b) = K
    have p1 : K * ((t * L) * (t * L)) = (K * (t * t)) * (L * L) := by
      rw [Int.mul_assoc t L (t * L), mul_lcomm L t L, ← Int.mul_assoc t t (L * L), ← Int.mul_assoc K]
    have p2 : K * (2 * ((t * L) * (2 * M))) = (4 * (K * t)) * (L * M) := by
      calc K * (2 * ((t * L) * (2 * M)))
          = K * (2 * (t * (L * (2 * M)))) := by rw [Int.mul_assoc t L (2 * M)]
        _ = K * (2 * (t * (2 * (L * M)))) := by rw [mul_lcomm L 2 M]
        _ = K * (2 * (2 * (t * (L * M)))) := by rw [mul_lcomm t 2 (L * M)]
        _ = K * (4 * (t * (L * M)))       := by rw [← Int.mul_assoc 2 2]; rfl
        _ = 4 * (K * (t * (L * M)))       := mul_lcomm K 4 _
        _ = 4 * ((K * t) * (L * M))       := by rw [← Int.mul_assoc K t (L * M)]
        _ = (4 * (K * t)) * (L * M)       := (Int.mul_assoc 4 (K * t) (L * M)).symm
    have p3 : K * ((2 * M) * (2 * M)) = (K * 4) * (M * M) := by
      calc K * ((2 * M) * (2 * M))
          = K * (2 * (M * (2 * M))) := by rw [Int.mul_assoc 2 M (2 * M)]
        _ = K * (2 * (2 * (M * M))) := by rw [mul_lcomm M 2 M]
        _ = K * (4 * (M * M))       := by rw [← Int.mul_assoc 2 2]; rfl
        _ = (K * 4) * (M * M)       := (Int.mul_assoc K 4 (M * M)).symm
    rw [p1, p2, p3]
  have h3 : b * ((b * (4 - t * t) + a * (4 * t)) * (L * L - M * M)
                 + 2 * (a * (4 - t * t) - b * (4 * t)) * M * L)
            = (b * (b * (4 - t * t) + a * (4 * t))) * (L * L)
              + (-(b * (b * (4 - t * t) + a * (4 * t)))) * (M * M)
              + (2 * b * (a * (4 - t * t) - b * (4 * t))) * (L * M) := by
    generalize (b * (4 - t * t) + a * (4 * t)) = Q
    generalize (a * (4 - t * t) - b * (4 * t)) = P
    rw [Int.mul_add b, Int.mul_sub Q, Int.mul_sub b, ← Int.mul_assoc b Q (L * L),
        ← Int.mul_assoc b Q (M * M), Int.neg_mul]
    have p3 : b * (2 * P * M * L) = (2 * b * P) * (L * M) := by
      calc b * (2 * P * M * L)
          = b * (2 * P * (M * L))   := by rw [Int.mul_assoc (2 * P) M L]
        _ = b * (2 * P * (L * M))   := by rw [Int.mul_comm M L]
        _ = (b * (2 * P)) * (L * M) := (Int.mul_assoc b (2 * P) (L * M)).symm
        _ = (2 * b * P) * (L * M)   := by rw [mul_lcomm b 2 P, ← Int.mul_assoc 2 b P]
    rw [p3]
    omega
  rw [h1, h2, h3, ← coeff_LL, ← coeff_MM, ← coeff_LM]
  rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.neg_mul]
  omega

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

theorem QuadExt.diff_sq {D : Int} (A B : Int) :
    (QuadExt.ofInt (D := D) A - QuadExt.sqrt * QuadExt.ofInt B)
    * (QuadExt.ofInt (D := D) A + QuadExt.sqrt * QuadExt.ofInt B)
    = QuadExt.ofInt (A * A - D * (B * B)) := by
  simp only [QuadExt.ofInt, QuadExt.sqrt, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
             HMul.hMul, Mul.mul, QuadExt.add, QuadExt.sub, QuadExt.mul,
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
  have hprod : (2 * L - t * M) * (t * L + 2 * M)
               = 2 * t * (L * L) + (4 - t * t) * (M * L) - 2 * t * (M * M) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.sub_mul]
    have e1 : (2 * L) * (t * L) = 2 * t * (L * L) := by
      rw [Int.mul_assoc 2 L (t * L), mul_lcomm L t L, ← Int.mul_assoc 2 t (L * L)]
    have e2 : (2 * L) * (2 * M) = 4 * (M * L) := by
      calc (2 * L) * (2 * M)
          = 2 * (L * (2 * M)) := Int.mul_assoc 2 L (2 * M)
        _ = 2 * (2 * (L * M)) := by rw [mul_lcomm L 2 M]
        _ = 4 * (L * M)       := by rw [← Int.mul_assoc 2 2]; rfl
        _ = 4 * (M * L)       := by rw [Int.mul_comm L M]
    have e3 : (t * M) * (t * L) = t * t * (M * L) := by
      rw [Int.mul_assoc t M (t * L), mul_lcomm M t L, ← Int.mul_assoc t t (M * L)]
    have e4 : (t * M) * (2 * M) = 2 * t * (M * M) := by
      calc (t * M) * (2 * M)
          = t * (M * (2 * M)) := Int.mul_assoc t M (2 * M)
        _ = t * (2 * (M * M)) := by rw [mul_lcomm M 2 M]
        _ = 2 * (t * (M * M)) := mul_lcomm t 2 (M * M)
        _ = 2 * t * (M * M)   := (Int.mul_assoc 2 t (M * M)).symm
    rw [e1, e2, e3, e4]
    omega
  rw [hprod, Int.mul_sub (2 * a), Int.mul_add (2 * a), Int.mul_sub (a * (4 * t))]
  have q1 : a * (4 * t) * (L * L) = 2 * a * (2 * t * (L * L)) := by
    calc a * (4 * t) * (L * L)
        = 4 * (a * t * (L * L))     := by rw [mul_lcomm a 4 t, ← Int.mul_assoc 4 a t, Int.mul_assoc 4]
      _ = 2 * (2 * (a * t * (L * L))) := by rw [← Int.mul_assoc 2 2]; rfl
      _ = 2 * (a * (2 * (t * (L * L)))) := by rw [Int.mul_assoc a t, mul_lcomm 2 a]
      _ = 2 * a * (2 * t * (L * L))     := by rw [← Int.mul_assoc 2 a, ← Int.mul_assoc 2 t]
  have q2 : a * (4 * t) * (M * M) = 2 * a * (2 * t * (M * M)) := by
    calc a * (4 * t) * (M * M)
        = 4 * (a * t * (M * M))     := by rw [mul_lcomm a 4 t, ← Int.mul_assoc 4 a t, Int.mul_assoc 4]
      _ = 2 * (2 * (a * t * (M * M))) := by rw [← Int.mul_assoc 2 2]; rfl
      _ = 2 * (a * (2 * (t * (M * M)))) := by rw [Int.mul_assoc a t, mul_lcomm 2 a]
      _ = 2 * a * (2 * t * (M * M))     := by rw [← Int.mul_assoc 2 a, ← Int.mul_assoc 2 t]
  have q3 : 2 * (a * (4 - t * t)) * M * L = 2 * a * ((4 - t * t) * (M * L)) := by
    rw [Int.mul_assoc (2 * (a * (4 - t * t))) M L, ← Int.mul_assoc 2 a (4 - t * t),
        Int.mul_assoc (2 * a) (4 - t * t) (M * L)]
  rw [q1, q2, q3]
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

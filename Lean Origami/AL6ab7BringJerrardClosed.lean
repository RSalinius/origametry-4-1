module

public import Mathlib.Tactic.Ring

/-!
# Parametrización Cerrada de Bring–Jerrard para el Caso 7 de AL6ab7aa
Formalización en Lean 4 + Mathlib sobre cualquier anillo conmutativo R (cero `sorry`).

Demuestra que al escalar por el denominador común D_BJ = 8·A·(A + 4)³ y elegir
(sScaled, yScaled, gScaled) explícitamente:
  1. `H_BJ_is_bring_jerrard`: los coeficientes de u⁷, u⁶ y u⁵ se anulan idénticamente,
     produciendo una óctica exacta en forma de Bring–Jerrard:
       H_BJ(u) = h₈ u⁸ + h₄ u⁴ + h₃ u³ + h₂ u² + h₁ u + h₀.
  2. `h1_factored_linear_in_X`: el coeficiente h₁ factoriza exactamente 128·B²·x₀
     por un cofactor estrictamente lineal en X = x₀², en B y en c.
  3. `H_BJ_neg_u`: simetría exacta H_BJ(c, -x₀, A, B, -u) = H_BJ(c, x₀, A, B, u).
-/

@[expose] public section

namespace Origametry41.AL6ab7BringJerrardClosed

variable {R : Type*} [CommRing R]

-- ============================================================================
-- 1. Bloques afín-lineales de 2·H(u)
-- ============================================================================

def tNum (x0 A B u : R) : R := -A * u ^ 2 + 4 * x0 * u - B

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

def Dg (x0 A B u : R) : R :=
  32 * u * (tNum x0 A B u - 4 * u ^ 2) ^ 2

-- ============================================================================
-- 2. Descomposición general por potencias de u (rápida en `ring`)
-- ============================================================================

def combPoly (D S Y G c x0 A B u : R) : R :=
  D * (F0 x0 A B u + c * Fc x0 A B u) + S * Fx x0 A B u + Y * Fy x0 A B u + G * Dg x0 A B u

def c8 (D c A : R) : R := D * (8 * A ^ 2 + c * (2 * A ^ 3))
def c7 (D S c x0 A : R) : R := D * (-64 * A * x0 + c * (-16 * A ^ 2 * x0)) + S * (4 * A ^ 2)
def c6 (D S Y c x0 A B : R) : R :=
  D * ((128 * x0 ^ 2 + 16 * A * B + 32 * A ^ 2 + 512) +
       c * (8 * A ^ 3 - 32 * A ^ 2 + 2 * A ^ 2 * B + 32 * A * x0 ^ 2))
  + S * (-32 * A * x0)
  + Y * (16 * A * (A + 4))
def c5 (D S Y G c x0 A B : R) : R :=
  D * ((-64 * B * x0 - 256 * A * x0) + c * (-64 * A ^ 2 * x0 + 256 * A * x0 + 512 * x0))
  + S * (4 * (16 * x0 ^ 2 + 2 * A * B - 4 * A ^ 2 - 64 * A - 64))
  + Y * (-128 * x0 * (A + 2))
  + G * (32 * (A + 4) ^ 2)
def c4 (D S Y G c x0 A B : R) : R :=
  D * ((8 * B ^ 2 + 512 * x0 ^ 2 + 64 * A * B + 2048) +
       c * (-2 * A * B ^ 2 - 32 * B * x0 ^ 2 + 8 * A ^ 2 * B + 128 * A * x0 ^ 2
            - 512 * x0 ^ 2 - 64 * A * B - 256 * B + 1024 * A + 2048))
  + S * (4 * (-8 * x0 * B + 32 * A * x0 + 256 * x0))
  + Y * (16 * (16 * x0 ^ 2 + 2 * B * (A + 2) - 16 * (A + 4)))
  + G * (-256 * (A + 4) * x0)
def c3 (D S Y G c x0 A B : R) : R :=
  D * ((-256 * B * x0) + c * (16 * B ^ 2 * x0 + 256 * B * x0 - 2048 * x0))
  + S * (4 * (B ^ 2 - 64 * x0 ^ 2 - 8 * A * B - 64 * B + 256))
  + Y * (-128 * x0 * (B - 8))
  + G * (32 * (16 * x0 ^ 2 + 2 * (A + 4) * B))
def c2 (D S Y G c x0 A B : R) : R :=
  D * ((32 * B ^ 2) + c * (-2 * B ^ 3 - 8 * A * B ^ 2 - 128 * B * x0 ^ 2 - 32 * B ^ 2))
  + S * (128 * x0 * B)
  + Y * (16 * B * (B - 16))
  + G * (-256 * x0 * B)
def c1 (D S G c x0 B : R) : R :=
  D * (c * (64 * B ^ 2 * x0)) + S * (-16 * B ^ 2) + G * (32 * B ^ 2)
def c0 (D c B : R) : R := D * (c * (-8 * B ^ 3))

theorem combPoly_expand (D S Y G c x0 A B u : R) :
    combPoly D S Y G c x0 A B u =
      c8 D c A * u ^ 8 + c7 D S c x0 A * u ^ 7 + c6 D S Y c x0 A B * u ^ 6 +
      c5 D S Y G c x0 A B * u ^ 5 + c4 D S Y G c x0 A B * u ^ 4 +
      c3 D S Y G c x0 A B * u ^ 3 + c2 D S Y G c x0 A B * u ^ 2 +
      c1 D S G c x0 B * u + c0 D c B := by
  unfold combPoly F0 Fc Fx Fy Dg tNum c8 c7 c6 c5 c4 c3 c2 c1 c0
  ring

-- ============================================================================
-- 3. Parametrización entera cerrada de Bring–Jerrard (D_BJ = 8·A·(A + 4)³)
-- ============================================================================

def D_bj (A : R) : R := 8 * A * (A + 4) ^ 3

def sScaled (c x0 A : R) : R := 32 * x0 * (A * c + 4) * (A + 4) ^ 3

def yScaled (c x0 A B : R) : R :=
  (A + 4) ^ 2 *
    (-4 * A ^ 3 * c - A ^ 2 * B * c + 16 * A ^ 2 * c - 16 * A ^ 2
     - 8 * A * B + 48 * A * c * x0 ^ 2 + 192 * x0 ^ 2 - 256)

def gScaled (c x0 A B : R) : R :=
  4 * x0 *
    (4 * A ^ 4 * c - 3 * A ^ 3 * B * c + 88 * A ^ 3 * c + 16 * A ^ 3
     - 10 * A ^ 2 * B * c - 12 * A ^ 2 * B + 32 * A ^ 2 * c * x0 ^ 2
     + 256 * A ^ 2 * c + 352 * A ^ 2 - 32 * A * B + 32 * A * c * x0 ^ 2
     + 128 * A * c + 128 * A * x0 ^ 2 + 1024 * A + 128 * x0 ^ 2 + 512)

def H_BJ (c x0 A B u : R) : R :=
  combPoly (D_bj A) (sScaled c x0 A) (yScaled c x0 A B) (gScaled c x0 A B) c x0 A B u

theorem bj_u7_zero (c x0 A : R) :
    c7 (D_bj A) (sScaled c x0 A) c x0 A = 0 := by
  unfold c7 D_bj sScaled; ring

theorem bj_u6_zero (c x0 A B : R) :
    c6 (D_bj A) (sScaled c x0 A) (yScaled c x0 A B) c x0 A B = 0 := by
  unfold c6 D_bj sScaled yScaled; ring

theorem bj_u5_zero (c x0 A B : R) :
    c5 (D_bj A) (sScaled c x0 A) (yScaled c x0 A B) (gScaled c x0 A B) c x0 A B = 0 := by
  unfold c5 D_bj sScaled yScaled gScaled; ring

/-- Cofactor lineal en (X = x₀², B, c) de h₁. -/
def h1Cofactor (c X A B : R) : R :=
  32 * (A + 1) * (A * c + 4) * X
  - A * B * (3 * A ^ 2 * c + 10 * A * c + 12 * A + 32)
  + 4 * A * c * (A ^ 3 + 22 * A ^ 2 + 64 * A + 32)
  + 32 * (5 * A ^ 2 + 8 * A - 16)

/-- TEOREMA 1: Factorización exacta de h₁ y linealidad en X = x₀², B y c. -/
theorem h1_factored_linear_in_X (c x0 A B : R) :
    c1 (D_bj A) (sScaled c x0 A) (gScaled c x0 A B) c x0 B =
    128 * B ^ 2 * x0 * h1Cofactor c (x0 ^ 2) A B := by
  unfold c1 D_bj sScaled gScaled h1Cofactor
  ring

/-- TEOREMA 2: H_BJ(u) es una óctica exacta en forma de Bring–Jerrard (p₇ = p₆ = p₅ = 0). -/
theorem H_BJ_is_bring_jerrard (c x0 A B u : R) :
    H_BJ c x0 A B u =
      (16 * A ^ 3 * (A + 4) ^ 3 * (A * c + 4)) * u ^ 8
      + c4 (D_bj A) (sScaled c x0 A) (yScaled c x0 A B) (gScaled c x0 A B) c x0 A B * u ^ 4
      + c3 (D_bj A) (sScaled c x0 A) (yScaled c x0 A B) (gScaled c x0 A B) c x0 A B * u ^ 3
      + c2 (D_bj A) (sScaled c x0 A) (yScaled c x0 A B) (gScaled c x0 A B) c x0 A B * u ^ 2
      + (128 * B ^ 2 * x0 * h1Cofactor c (x0 ^ 2) A B) * u
      + (-64 * A * (A + 4) ^ 3 * c * B ^ 3) := by
  unfold H_BJ
  rw [combPoly_expand, bj_u7_zero, bj_u6_zero, bj_u5_zero, h1_factored_linear_in_X]
  have h8 : c8 (D_bj A) c A = 16 * A ^ 3 * (A + 4) ^ 3 * (A * c + 4) := by
    unfold c8 D_bj; ring
  have h0 : c0 (D_bj A) c B = -64 * A * (A + 4) ^ 3 * c * B ^ 3 := by
    unfold c0 D_bj; ring
  rw [h8, h0]
  ring

/-- TEOREMA 3: Invariancia exacta de la familia de Bring–Jerrard bajo (x₀, u) ↦ (-x₀, -u). -/
theorem H_BJ_neg_u (c x0 A B u : R) :
    H_BJ c (-x0) A B (-u) = H_BJ c x0 A B u := by
  unfold H_BJ combPoly D_bj sScaled yScaled gScaled F0 Fc Fx Fy Dg tNum
  ring

end Origametry41.AL6ab7BringJerrardClosed

end

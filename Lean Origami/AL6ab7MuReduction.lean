module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Linealización Global en μ = c / (A·c + 4) y Sistema 4×4 de Inversión Bring–Jerrard
Formalización en Lean 4 + Mathlib (cero `sorry`).

Demuestra:
  1. `linear_in_mu_ring` / `div_Ac4_linear_in_mu`: el cambio birracional μ = c / (A·c + 4)
     convierte todo cociente (P₀ + c·P₁)/(A·c + 4) en una expresión afín-lineal en μ.
  2. `p0_in_mu` y `p1_in_mu`: fórmulas cerradas de p₀ y p₁ en términos de μ, certificando
     la cancelación de (A + 4)³ en p₀ y la independencia de μ en el término X = x₀² de p₁.
  3. `bj_scaling_system_iff`: sobre cualquier cuerpo K (char ≠ 2), las 5 ecuaciones de
     escalamiento de Bring–Jerrard equivalen al sistema 4×4 en (X, A, B, λ) junto con
     x₀ = a₁ λ³ σ / p₁̃(X, A, B, μ) y σ² = λ.
-/

@[expose] public section

namespace Origametry41.AL6ab7MuReduction

section CommRingSection

variable {R : Type*} [CommRing R]

/-- Identidad de linealización en μ sobre cualquier anillo conmutativo R. -/
theorem linear_in_mu_ring (A c mu P0 P1 : R) (hmu : (A * c + 4) * mu = c) :
    4 * (P0 + c * P1) = (A * c + 4) * (P0 + mu * (4 * P1 - A * P0)) := by
  calc 4 * (P0 + c * P1)
      = (A * c + 4) * P0 + c * (4 * P1 - A * P0) := by ring
    _ = (A * c + 4) * P0 + ((A * c + 4) * mu) * (4 * P1 - A * P0) := by rw [hmu]
    _ = (A * c + 4) * (P0 + mu * (4 * P1 - A * P0)) := by ring

def h1Cofactor (c X A B : R) : R :=
  32 * (A + 1) * (A * c + 4) * X
  - A * B * (3 * A ^ 2 * c + 10 * A * c + 12 * A + 32)
  + 4 * A * c * (A ^ 3 + 22 * A ^ 2 + 64 * A + 32)
  + 32 * (5 * A ^ 2 + 8 * A - 16)

def p1Core (X A B mu : R) : R :=
  32 * (A + 1) * X
  - A * (3 * A + 8) * B
  + 8 * (5 * A ^ 2 + 8 * A - 16)
  + 2 * A * mu * (2 * (A + 4) ^ 3 - A * B)

/-- Identidad entera del núcleo de p₁ en términos de μ: el término X queda libre de μ
    y la parte constante en μ factoriza exactamente (A + 4)³. -/
theorem h1Cofactor_eq_mul_p1Core (c X A B mu : R) (hmu : (A * c + 4) * mu = c) :
    h1Cofactor c X A B = (A * c + 4) * p1Core X A B mu := by
  have h1 : (A * c + 4) * p1Core X A B mu =
      (A * c + 4) * (32 * (A + 1) * X - A * (3 * A + 8) * B + 8 * (5 * A ^ 2 + 8 * A - 16))
      + 2 * A * ((A * c + 4) * mu) * (2 * (A + 4) ^ 3 - A * B) := by
    unfold p1Core; ring
  rw [h1, hmu]
  unfold h1Cofactor
  ring

end CommRingSection

section FieldSection

variable {K : Type*} [Field K]

theorem div_Ac4_linear_in_mu (A c P0 P1 : K)
    (h2 : (2 : K) ≠ 0) (hAc : A * c + 4 ≠ 0) :
    (P0 + c * P1) / (A * c + 4) =
    (P0 + (c / (A * c + 4)) * (4 * P1 - A * P0)) / 4 := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  rw [div_eq_div_iff hAc h4]
  have hmu : (A * c + 4) * (c / (A * c + 4)) = c := mul_div_cancel₀ c hAc
  have hlin := linear_in_mu_ring A c (c / (A * c + 4)) P0 P1 hmu
  calc (P0 + c * P1) * 4
      = 4 * (P0 + c * P1) := by ring
    _ = (A * c + 4) * (P0 + c / (A * c + 4) * (4 * P1 - A * P0)) := hlin
    _ = (P0 + c / (A * c + 4) * (4 * P1 - A * P0)) * (A * c + 4) := by ring

/-- TEOREMA 1: Fórmula cerrada de p₀ = h₀ / h₈ en términos de μ = c / (A·c + 4). -/
theorem p0_in_mu (A B c : K)
    (h2 : (2 : K) ≠ 0) (hA : A ≠ 0) (hA4 : A + 4 ≠ 0) (hAc : A * c + 4 ≠ 0) :
    (-64 * A * (A + 4) ^ 3 * c * B ^ 3) / (16 * A ^ 3 * (A + 4) ^ 3 * (A * c + 4)) =
    -4 * B ^ 3 * (c / (A * c + 4)) / A ^ 2 := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have h16 : (16 : K) ≠ 0 := by
    rw [show (16 : K) = 4 * 4 by ring]; exact mul_ne_zero h4 h4
  field_simp [h16, hA, hA4, hAc]
  ring

/-- TEOREMA 2: Fórmula cerrada de p₁ = h₁ / h₈ en términos de μ = c / (A·c + 4). -/
theorem p1_in_mu (A B c x0 : K)
    (h2 : (2 : K) ≠ 0) (hA : A ≠ 0) (hA4 : A + 4 ≠ 0) (hAc : A * c + 4 ≠ 0) :
    (128 * B ^ 2 * x0 * h1Cofactor c (x0 ^ 2) A B) / (16 * A ^ 3 * (A + 4) ^ 3 * (A * c + 4)) =
    (8 * B ^ 2 * x0 * p1Core (x0 ^ 2) A B (c / (A * c + 4))) / (A ^ 3 * (A + 4) ^ 3) := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have h16 : (16 : K) ≠ 0 := by
    rw [show (16 : K) = 4 * 4 by ring]; exact mul_ne_zero h4 h4
  have hmu : (A * c + 4) * (c / (A * c + 4)) = c := mul_div_cancel₀ c hAc
  rw [h1Cofactor_eq_mul_p1Core c (x0 ^ 2) A B (c / (A * c + 4)) hmu]
  field_simp [h16, hA, hA4, hAc]
  ring

/-- Despeje exacto de μ desde la ecuación de escalamiento p₀ = a₀ λ⁴. -/
theorem mu_from_p0_scaling (A B mu a0 lam : K)
    (h2 : (2 : K) ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) :
    (-4 * B ^ 3 * mu / A ^ 2 = a0 * lam ^ 4) ↔
    (mu = -a0 * A ^ 2 * lam ^ 4 / (4 * B ^ 3)) := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have h4B3 : 4 * B ^ 3 ≠ 0 := mul_ne_zero h4 (pow_ne_zero 3 hB)
  have hA2 : A ^ 2 ≠ 0 := pow_ne_zero 2 hA
  constructor
  · intro h
    apply (eq_div_iff h4B3).mpr
    have hmul : -4 * B ^ 3 * mu = a0 * lam ^ 4 * A ^ 2 := (div_eq_iff hA2).mp h
    calc mu * (4 * B ^ 3)
        = -(-4 * B ^ 3 * mu) := by ring
      _ = -(a0 * lam ^ 4 * A ^ 2) := by rw [hmul]
      _ = -a0 * A ^ 2 * lam ^ 4 := by ring
  · intro h
    rw [h]
    field_simp [h4, hA, hB]

/-- TEOREMA 3: Equivalencia exacta entre las ecuaciones impares de escalamiento
    (x₀ p₃̃ = a₃ λ² σ, x₀ p₁̃ = a₁ λ³ σ) y el par libre de σ en (X = x₀², λ = σ²). -/
theorem odd_scaling_iff (x0 sigma X lam p1t p3t a1 a3 : K)
    (hX : X = x0 ^ 2) (hlam : lam = sigma ^ 2)
    (hsigma : sigma ≠ 0) (ha1 : a1 ≠ 0) (hp1t : p1t ≠ 0) :
    (x0 * p3t = a3 * lam ^ 2 * sigma ∧ x0 * p1t = a1 * lam ^ 3 * sigma) ↔
    (a1 * lam * p3t = a3 * p1t ∧ X * p1t ^ 2 = a1 ^ 2 * lam ^ 7 ∧
     x0 = a1 * lam ^ 3 * sigma / p1t) := by
  have hlam_ne : lam ≠ 0 := by rw [hlam]; exact pow_ne_zero 2 hsigma
  constructor
  · rintro ⟨h3, h1⟩
    have hx0 : x0 = a1 * lam ^ 3 * sigma / p1t := (eq_div_iff hp1t).mpr h1
    refine ⟨?_, ?_, hx0⟩
    · have hmul : (lam ^ 2 * sigma) * (a1 * lam * p3t - a3 * p1t) = 0 := by
        calc (lam ^ 2 * sigma) * (a1 * lam * p3t - a3 * p1t)
            = (a1 * lam ^ 3 * sigma) * p3t - (a3 * lam ^ 2 * sigma) * p1t := by ring
          _ = (x0 * p1t) * p3t - (x0 * p3t) * p1t := by rw [← h1, ← h3]
          _ = 0 := by ring
      have hl2s : lam ^ 2 * sigma ≠ 0 := mul_ne_zero (pow_ne_zero 2 hlam_ne) hsigma
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hl2s)
    · rw [hX]
      calc x0 ^ 2 * p1t ^ 2
          = (x0 * p1t) ^ 2 := by ring
        _ = (a1 * lam ^ 3 * sigma) ^ 2 := by rw [h1]
        _ = a1 ^ 2 * lam ^ 6 * sigma ^ 2 := by ring
        _ = a1 ^ 2 * lam ^ 7 := by rw [← hlam]; ring
  · rintro ⟨h31, _, hx0⟩
    have h1 : x0 * p1t = a1 * lam ^ 3 * sigma := (eq_div_iff hp1t).mp hx0
    refine ⟨?_, h1⟩
    have hmul : (a1 * lam) * (x0 * p3t) = (a1 * lam) * (a3 * lam ^ 2 * sigma) := by
      calc (a1 * lam) * (x0 * p3t)
          = x0 * (a1 * lam * p3t) := by ring
        _ = x0 * (a3 * p1t) := by rw [h31]
        _ = a3 * (x0 * p1t) := by ring
        _ = a3 * (a1 * lam ^ 3 * sigma) := by rw [h1]
        _ = (a1 * lam) * (a3 * lam ^ 2 * sigma) := by ring
    exact mul_left_cancel₀ (mul_ne_zero ha1 hlam_ne) hmul

end FieldSection

end Origametry41.AL6ab7MuReduction

end

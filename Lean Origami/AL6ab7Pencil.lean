module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Teorema de Simetría de Haz (GL₂) y Reducción Canónica de AL6ab7aa
Formalización en Lean 4 + Mathlib (cero `sorry`).

Demuestra:
  1. `incAL7_eq_lin`: toda incidencia directa AL7 es una forma lineal exacta
     en el vector de 5 coordenadas (α, β, γ, p, q) con p = αx + βy, q = βx - αy.
  2. `incAL7_pencil_comb`: sobre cualquier cuerpo K, cualquier combinación lineal
     λ·incAL7(Q₁, M₁) + μ·incAL7(Q₂, M₂) con α'² + β'² ≠ 0 vuelve a ser una
     incidencia directa incAL7(Q', M') (explicando el núcleo 2D del jacobiano).
  3. `canonical_M2_quadratic_in_u`: en la forma canónica (α₂ = 0, β₂ = 1),
     la segunda ecuación de AL6ab7aa es exactamente cuadrática en u.
-/

@[expose] public section

namespace Origametry41.AL6ab7Pencil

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

/-- Incidencia directa AL7: Ref_{a(t)}(Q) ∈ Ref_{b(u)}(M). -/
def incAL7 (c s x0 y0 x y α β γ t u : R) : R :=
  globalU c s α β u * refX x y t +
  globalV c s α β u * refY x y t +
  globalW c s x0 y0 α β γ u * refZ t

/-- Forma linealizada de AL7 en las 5 coordenadas (α, β, γ, p, q). -/
def incAL7Lin (c s x0 y0 α β γ p q t u : R) : R :=
  let A := (4 - u ^ 2) * (4 - t ^ 2) + 16 * t * u
  let B := 4 * t * (4 - u ^ 2) - 4 * u * (4 - t ^ 2)
  (c * A + s * B) * p + (s * A - c * B) * q +
  globalU c s α β u * t ^ 3 +
  globalV c s α β u * (-2 * t ^ 2) +
  globalW c s x0 y0 α β γ u * refZ t

/-- TEOREMA 1: La incidencia AL7 depende de (Q, M) de modo estrictamente lineal
    a través del vector 5D (α, β, γ, αx + βy, βx - αy). -/
theorem incAL7_eq_lin (c s x0 y0 x y α β γ t u : R) :
    incAL7 c s x0 y0 x y α β γ t u =
    incAL7Lin c s x0 y0 α β γ (α * x + β * y) (β * x - α * y) t u := by
  unfold incAL7 incAL7Lin globalU globalV globalW dualU dualV dualW refX refY refZ
  ring

/-- Linealidad exacta de `incAL7Lin` en las 5 coordenadas (α, β, γ, p, q). -/
theorem incAL7Lin_linear_comb (c s x0 y0 t u : R)
    (lam mu α1 β1 γ1 p1 q1 α2 β2 γ2 p2 q2 : R) :
    lam * incAL7Lin c s x0 y0 α1 β1 γ1 p1 q1 t u +
    mu * incAL7Lin c s x0 y0 α2 β2 γ2 p2 q2 t u =
    incAL7Lin c s x0 y0
      (lam * α1 + mu * α2) (lam * β1 + mu * β2) (lam * γ1 + mu * γ2)
      (lam * p1 + mu * p2) (lam * q1 + mu * q2) t u := by
  unfold incAL7Lin globalW globalU globalV dualU dualV dualW refZ
  ring

/-- TEOREMA 3 (Reducción Canónica): En la normalización M₂ : y + γ = 0 (α = 0, β = 1),
    el término u³ se anula idénticamente y la incidencia es cuadrática en u. -/
theorem canonical_M2_quadratic_in_u (c s x0 y0 x y γ t u : R) :
    incAL7 c s x0 y0 x y 0 1 γ t u =
    (-s * refX x y t + c * refY x y t + (γ - 2 + s * x0 - c * y0) * refZ t) * u ^ 2 +
    (4 * c * refX x y t + 4 * s * refY x y t + (-4 * c * x0 - 4 * s * y0) * refZ t) * u +
    (4 * s * refX x y t - 4 * c * refY x y t + (4 * γ - 4 * s * x0 + 4 * c * y0) * refZ t) := by
  unfold incAL7 globalW globalU globalV dualU dualV dualW refX refY refZ
  ring

end CommRingSection

section FieldSection

variable {K : Type*} [Field K]

theorem recover_p (α β p q : K) (hN : α ^ 2 + β ^ 2 ≠ 0) :
    α * ((α * p + β * q) / (α ^ 2 + β ^ 2)) +
    β * ((β * p - α * q) / (α ^ 2 + β ^ 2)) = p := by
  field_simp
  ring

theorem recover_q (α β p q : K) (hN : α ^ 2 + β ^ 2 ≠ 0) :
    β * ((α * p + β * q) / (α ^ 2 + β ^ 2)) -
    α * ((β * p - α * q) / (α ^ 2 + β ^ 2)) = q := by
  field_simp
  ring

/-- TEOREMA 2 (Simetría de Haz GL₂ de AL6ab7aa):
    Toda combinación lineal λ·incAL7(Q₁, M₁) + μ·incAL7(Q₂, M₂) con dirección
    no isotrópica (α'² + β'² ≠ 0) es idénticamente una incidencia incAL7(Q', M')
    con punto Q' y recta M' explícitos. -/
theorem incAL7_pencil_comb (c s x0 y0 t u : K)
    (lam mu x1 y1 α1 β1 γ1 x2 y2 α2 β2 γ2 : K)
    (hN : (lam * α1 + mu * α2) ^ 2 + (lam * β1 + mu * β2) ^ 2 ≠ 0) :
    let α' := lam * α1 + mu * α2
    let β' := lam * β1 + mu * β2
    let γ' := lam * γ1 + mu * γ2
    let p' := lam * (α1 * x1 + β1 * y1) + mu * (α2 * x2 + β2 * y2)
    let q' := lam * (β1 * x1 - α1 * y1) + mu * (β2 * x2 - α2 * y2)
    let x' := (α' * p' + β' * q') / (α' ^ 2 + β' ^ 2)
    let y' := (β' * p' - α' * q') / (α' ^ 2 + β' ^ 2)
    lam * incAL7 c s x0 y0 x1 y1 α1 β1 γ1 t u +
    mu * incAL7 c s x0 y0 x2 y2 α2 β2 γ2 t u =
    incAL7 c s x0 y0 x' y' α' β' γ' t u := by
  dsimp only
  rw [incAL7_eq_lin, incAL7_eq_lin, incAL7Lin_linear_comb, incAL7_eq_lin]
  rw [recover_p _ _ _ _ hN, recover_q _ _ _ _ hN]

end FieldSection

end Origametry41.AL6ab7Pencil

end

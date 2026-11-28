module

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Criterio de Jordan para S_n (soporte formal de certificados Dedekind)
Módulo sobre Mathlib (cero `sorry`). Piezas de Mathlib usadas:
`Equiv.Perm (Fin n)` como S_n, `Equiv.swap` para trasposiciones,
`Equiv.swap_apply_apply` (conjugación de trasposiciones),
`Equiv.Perm.closure_isSwap` (las trasposiciones generan todo S_n) y
`Subgroup (Equiv.Perm (Fin n))` para los subgrupos.
Prueba formalmente que todo subgrupo G ≤ S_n que:
  (1) es transitivo (e.g. contiene un n-ciclo),
  (2) contiene un (n-1)-ciclo, y
  (3) contiene una trasposición (o un elemento cuya potencia impar es una trasposición)
satisface G = S_n.
-/

@[expose] public section

namespace Origametry41.JordanSn

open Equiv

/-- Transitividad de un subgrupo de S_n. -/
def IsTransitive {n : Nat} (G : Subgroup (Perm (Fin n))) : Prop :=
  ∀ x y : Fin n, ∃ g ∈ G, g x = y

/-- 2-transitividad (sobre pares de puntos distintos). -/
def IsTwoTransitive {n : Nat} (G : Subgroup (Perm (Fin n))) : Prop :=
  ∀ a b c d : Fin n, a ≠ b → c ≠ d → ∃ g ∈ G, g a = c ∧ g b = d

/-- `h` fija `p0` y actúa como (n-1)-ciclo sobre el resto. -/
def IsPointStabilizerCycle {n : Nat} (h : Perm (Fin n)) (p0 : Fin n) : Prop :=
  h p0 = p0 ∧ ∀ x y : Fin n, x ≠ p0 → y ≠ p0 → ∃ k : Nat, (h ^ k) x = y

theorem two_transitive_of_trans_and_cycle {n : Nat} (G : Subgroup (Perm (Fin n)))
    (htrans : IsTransitive G) {h : Perm (Fin n)} {p0 : Fin n}
    (hh : h ∈ G) (hcyc : IsPointStabilizerCycle h p0) :
    IsTwoTransitive G := by
  intro a b c d hab hcd
  obtain ⟨g1, hg1, hg1a⟩ := htrans a p0
  obtain ⟨g2, hg2, hg2c⟩ := htrans c p0
  have hb' : g1 b ≠ p0 := by
    intro heq
    exact hab (g1.injective (heq.trans hg1a.symm)).symm
  have hd' : g2 d ≠ p0 := by
    intro heq
    exact hcd (g2.injective (heq.trans hg2c.symm)).symm
  obtain ⟨k, hk⟩ := hcyc.2 (g1 b) (g2 d) hb' hd'
  refine ⟨g2⁻¹ * ((h ^ k) * g1), ?_, ?_, ?_⟩
  · exact G.mul_mem (G.inv_mem hg2) (G.mul_mem (G.pow_mem hh k) hg1)
  · rw [Perm.mul_apply, Perm.mul_apply, hg1a,
      Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hcyc.1 k, Perm.inv_eq_iff_eq, hg2c]
  · rw [Perm.mul_apply, Perm.mul_apply, hk, Perm.inv_eq_iff_eq]

/-- TEOREMA PRINCIPAL DE CERTIFICACIÓN: si G ≤ S_n es transitivo, contiene un
    (n-1)-ciclo y contiene al menos una trasposición, entonces G = S_n. -/
theorem jordan_Sn_criterion {n : Nat} (G : Subgroup (Perm (Fin n)))
    (htrans : IsTransitive G)
    (hcyc : ∃ h p0, h ∈ G ∧ IsPointStabilizerCycle h p0)
    (hswap0 : ∃ a b, a ≠ b ∧ Equiv.swap a b ∈ G) :
    G = ⊤ := by
  obtain ⟨h, p0, hh, hp0⟩ := hcyc
  have h2 := two_transitive_of_trans_and_cycle G htrans hh hp0
  obtain ⟨a, b, hab, hmem⟩ := hswap0
  have hall : ∀ x y : Fin n, x ≠ y → Equiv.swap x y ∈ G := by
    intro x y hxy
    obtain ⟨g, hg, hga, hgb⟩ := h2 a b x y hab hxy
    have hconj := Equiv.swap_apply_apply g a b
    rw [hga, hgb] at hconj
    rw [hconj]
    exact G.mul_mem (G.mul_mem hg hmem) (G.inv_mem hg)
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
  rintro σ ⟨x, y, hxy, rfl⟩
  exact hall x y hxy

-- ============================================================================
-- Extracción de trasposición desde potencia impar (AL6ab7aa y AL6ab7ab)
-- ============================================================================

theorem Perm.two_cycle_pow {n : Nat} (σ : Perm (Fin n)) (a b : Fin n)
    (hab : σ a = b) (hba : σ b = a) :
    ∀ k : Nat,
      ((σ ^ (2 * k)) a = a ∧ (σ ^ (2 * k)) b = b) ∧
      ((σ ^ (2 * k + 1)) a = b ∧ (σ ^ (2 * k + 1)) b = a) := by
  intro k
  induction k with
  | zero => simp [hab, hba]
  | succ k ih =>
    have heven : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have ha2 : (σ ^ (2 * (k + 1))) a = a := by
      rw [heven, pow_succ', Perm.mul_apply, ih.2.1, hba]
    have hb2 : (σ ^ (2 * (k + 1))) b = b := by
      rw [heven, pow_succ', Perm.mul_apply, ih.2.2, hab]
    have ha3 : (σ ^ (2 * (k + 1) + 1)) a = b := by
      rw [pow_succ', Perm.mul_apply, ha2, hab]
    have hb3 : (σ ^ (2 * (k + 1) + 1)) b = a := by
      rw [pow_succ', Perm.mul_apply, hb2, hba]
    exact ⟨⟨ha2, hb2⟩, ⟨ha3, hb3⟩⟩

/-- Si σ tiene un 2-ciclo (a b) y σ^(2k+1) fija todos los demás elementos,
    entonces σ^(2k+1) es exactamente la trasposición (a b). -/
theorem transposition_from_odd_power {n : Nat} (σ : Perm (Fin n)) (a b : Fin n) (k : Nat)
    (hab : σ a = b) (hba : σ b = a)
    (hrest : ∀ x : Fin n, x ≠ a → x ≠ b → (σ ^ (2 * k + 1)) x = x) :
    σ ^ (2 * k + 1) = Equiv.swap a b := by
  refine Equiv.ext fun x => ?_
  by_cases hxa : x = a
  · rw [hxa, Equiv.swap_apply_left]
    exact (Perm.two_cycle_pow σ a b hab hba k).2.1
  · by_cases hxb : x = b
    · rw [hxb, Equiv.swap_apply_right]
      exact (Perm.two_cycle_pow σ a b hab hba k).2.2
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      exact hrest x hxa hxb

/-- Corolario para AL6ab7aa (S_11, p = 11, tipo (1, 2, 3, 5) ⇒ σ^15 = swap). -/
theorem cert_S11_from_dedekind (G : Subgroup (Perm (Fin 11)))
    (htrans : IsTransitive G)
    (hcyc10 : ∃ h p0, h ∈ G ∧ IsPointStabilizerCycle h p0)
    (σ : Perm (Fin 11)) (hσ : σ ∈ G) (a b : Fin 11) (hne : a ≠ b)
    (hab : σ a = b) (hba : σ b = a)
    (hrest : ∀ x : Fin 11, x ≠ a → x ≠ b → (σ ^ 15) x = x) :
    G = ⊤ := by
  have hswap : σ ^ 15 = Equiv.swap a b :=
    transposition_from_odd_power σ a b 7 hab hba hrest
  apply jordan_Sn_criterion G htrans hcyc10
  refine ⟨a, b, hne, ?_⟩
  rw [← hswap]
  exact G.pow_mem hσ 15

/-- Corolario para AL6ab7ab (S_15, p = 163, tipo (2, 13) ⇒ σ^13 = swap). -/
theorem cert_S15_from_dedekind (G : Subgroup (Perm (Fin 15)))
    (htrans : IsTransitive G)
    (hcyc14 : ∃ h p0, h ∈ G ∧ IsPointStabilizerCycle h p0)
    (σ : Perm (Fin 15)) (hσ : σ ∈ G) (a b : Fin 15) (hne : a ≠ b)
    (hab : σ a = b) (hba : σ b = a)
    (hrest : ∀ x : Fin 15, x ≠ a → x ≠ b → (σ ^ 13) x = x) :
    G = ⊤ := by
  have hswap : σ ^ 13 = Equiv.swap a b :=
    transposition_from_odd_power σ a b 6 hab hba hrest
  apply jordan_Sn_criterion G htrans hcyc14
  refine ⟨a, b, hne, ?_⟩
  rw [← hswap]
  exact G.pow_mem hσ 13

end Origametry41.JordanSn

end

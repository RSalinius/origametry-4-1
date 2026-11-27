/-!
# Criterio de Jordan para S_n (soporte formal de certificados Dedekind)
Módulo autocontenido en Lean 4 puro (cero imports, cero `sorry`).
Prueba formalmente que todo subgrupo G ≤ S_n que:
  (1) es transitivo (e.g. contiene un n-ciclo),
  (2) contiene un (n-1)-ciclo, y
  (3) contiene una trasposición (o un elemento cuya potencia impar es una trasposición)
satisface G = S_n.
-/

namespace Origametry41.JordanSn

-- ============================================================================
-- 1. Grupo simétrico S_n como biyecciones explícitas en Fin n
-- ============================================================================

structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

theorem Perm.ext {n : Nat} {f g : Perm n} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with | mk tf ifn li ri =>
  cases g with | mk tg ign lj rj =>
  have htf : tf = tg := funext h
  subst htf
  have hif : ifn = ign := by
    funext y
    have h1 := li (ign y)
    rw [rj y] at h1
    exact h1
  subst hif
  rfl

def Perm.id (n : Nat) : Perm n where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl

def Perm.comp {n : Nat} (f g : Perm n) : Perm n where
  toFun x := f.toFun (g.toFun x)
  invFun x := g.invFun (f.invFun x)
  left_inv x := by dsimp only; rw [f.left_inv, g.left_inv]
  right_inv x := by dsimp only; rw [g.right_inv, f.right_inv]

def Perm.inv {n : Nat} (f : Perm n) : Perm n where
  toFun := f.invFun
  invFun := f.toFun
  left_inv := f.right_inv
  right_inv := f.left_inv

def Perm.pow {n : Nat} (f : Perm n) : Nat → Perm n
  | 0 => Perm.id n
  | k + 1 => Perm.comp f (Perm.pow f k)

theorem Perm.injective {n : Nat} (f : Perm n) {x y : Fin n}
    (h : f.toFun x = f.toFun y) : x = y := by
  have h1 := congrArg f.invFun h
  rw [f.left_inv, f.left_inv] at h1
  exact h1

-- ============================================================================
-- 2. Trasposiciones y conjugación
-- ============================================================================

def swapFun {n : Nat} (a b x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

theorem swapFun_left {n : Nat} (a b : Fin n) : swapFun a b a = b := by
  unfold swapFun
  rw [if_pos rfl]

theorem swapFun_right {n : Nat} (a b : Fin n) : swapFun a b b = a := by
  unfold swapFun
  by_cases h : b = a
  · rw [if_pos h, h]
  · rw [if_neg h, if_pos rfl]

theorem swapFun_other {n : Nat} {a b x : Fin n} (ha : x ≠ a) (hb : x ≠ b) :
    swapFun a b x = x := by
  unfold swapFun
  rw [if_neg ha, if_neg hb]

theorem swapFun_invol {n : Nat} (a b x : Fin n) :
    swapFun a b (swapFun a b x) = x := by
  unfold swapFun
  by_cases hxa : x = a
  · rw [if_pos hxa]
    by_cases hba : b = a
    · rw [if_pos hba, hba, hxa]
    · rw [if_neg hba, if_pos rfl, hxa]
  · rw [if_neg hxa]
    by_cases hxb : x = b
    · rw [if_pos hxb, if_pos rfl, hxb]
    · rw [if_neg hxb, if_neg hxa, if_neg hxb]

def Perm.swap {n : Nat} (a b : Fin n) : Perm n where
  toFun := swapFun a b
  invFun := swapFun a b
  left_inv := swapFun_invol a b
  right_inv := swapFun_invol a b

theorem Perm.swap_self {n : Nat} (a : Fin n) : Perm.swap a a = Perm.id n := by
  apply Perm.ext
  intro x
  change swapFun a a x = x
  unfold swapFun
  by_cases h : x = a
  · rw [if_pos h, h]
  · rw [if_neg h, if_neg h]

theorem Perm.swap_comp_cancel {n : Nat} (a b : Fin n) (f : Perm n) :
    Perm.comp (Perm.swap a b) (Perm.comp (Perm.swap a b) f) = f := by
  apply Perm.ext
  intro x
  exact swapFun_invol a b (f.toFun x)

theorem Perm.conj_swap {n : Nat} (g : Perm n) (a b : Fin n) :
    Perm.comp g (Perm.comp (Perm.swap a b) g.inv) = Perm.swap (g.toFun a) (g.toFun b) := by
  apply Perm.ext
  intro x
  change g.toFun (swapFun a b (g.invFun x)) = swapFun (g.toFun a) (g.toFun b) x
  by_cases h1 : x = g.toFun a
  · rw [h1, g.left_inv, swapFun_left, swapFun_left]
  · have h1' : g.invFun x ≠ a := fun heq => h1 (by rw [← heq, g.right_inv])
    by_cases h2 : x = g.toFun b
    · rw [h2, g.left_inv, swapFun_right, swapFun_right]
    · have h2' : g.invFun x ≠ b := fun heq => h2 (by rw [← heq, g.right_inv])
      rw [swapFun_other h1' h2', g.right_inv, swapFun_other h1 h2]

-- ============================================================================
-- 3. Subgrupos de S_n y generación por trasposiciones
-- ============================================================================

structure PermSubgroup (n : Nat) where
  mem : Perm n → Prop
  id_mem : mem (Perm.id n)
  comp_mem : ∀ {f g}, mem f → mem g → mem (Perm.comp f g)
  inv_mem : ∀ {f}, mem f → mem f.inv

theorem PermSubgroup.pow_mem {n : Nat} (G : PermSubgroup n) {f : Perm n}
    (hf : G.mem f) : ∀ k : Nat, G.mem (Perm.pow f k) := by
  intro k
  induction k with
  | zero => exact G.id_mem
  | succ k ih => exact G.comp_mem hf ih

private theorem mem_of_fix_prefix {n : Nat} (G : PermSubgroup n)
    (hswap : ∀ a b, G.mem (Perm.swap a b)) :
    ∀ m : Nat, m ≤ n → ∀ f : Perm n,
      (∀ i : Fin n, i.val < n - m → f.toFun i = i) → G.mem f := by
  intro m
  induction m with
  | zero =>
    intro _ f hfix
    have hid : f = Perm.id n := by
      apply Perm.ext
      intro i
      have hi := i.isLt
      exact hfix i (by omega)
    rw [hid]
    exact G.id_mem
  | succ m ih =>
    intro hm f hfix
    let p : Fin n := ⟨n - (m + 1), by omega⟩
    let q : Fin n := f.toFun p
    let f' : Perm n := Perm.comp (Perm.swap p q) f
    have hf' : G.mem f' := by
      apply ih (by omega) f'
      intro i hi
      change swapFun p q (f.toFun i) = i
      by_cases hlt : i.val < n - (m + 1)
      · have hfi : f.toFun i = i := hfix i hlt
        rw [hfi]
        have hip : i ≠ p := by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp only [p] at hv
          omega
        have hiq : i ≠ q := by
          intro heq
          have hfp : f.toFun i = f.toFun p := by rw [hfi, heq]
          exact hip (f.injective hfp)
        exact swapFun_other hip hiq
      · have heq_val : i.val = n - (m + 1) := by omega
        have hip : i = p := Fin.ext heq_val
        rw [hip]
        exact swapFun_right p q
    have hrec : Perm.comp (Perm.swap p q) f' = f := Perm.swap_comp_cancel p q f
    rw [← hrec]
    exact G.comp_mem (hswap p q) hf'

/-- Si un subgrupo G ≤ S_n contiene todas las trasposiciones, entonces G = S_n. -/
theorem all_mem_of_all_swaps {n : Nat} (G : PermSubgroup n)
    (hswap : ∀ a b, G.mem (Perm.swap a b)) (f : Perm n) : G.mem f := by
  apply mem_of_fix_prefix G hswap n (Nat.le_refl n) f
  intro i hi
  omega

-- ============================================================================
-- 4. Transitividad + (n-1)-ciclo + trasposición ⇒ G = S_n
-- ============================================================================

def IsTransitive {n : Nat} (G : PermSubgroup n) : Prop :=
  ∀ x y : Fin n, ∃ g : Perm n, G.mem g ∧ g.toFun x = y

def IsTwoTransitive {n : Nat} (G : PermSubgroup n) : Prop :=
  ∀ a b c d : Fin n, a ≠ b → c ≠ d →
    ∃ g : Perm n, G.mem g ∧ g.toFun a = c ∧ g.toFun b = d

def IsPointStabilizerCycle {n : Nat} (h : Perm n) (p0 : Fin n) : Prop :=
  h.toFun p0 = p0 ∧
  ∀ x y : Fin n, x ≠ p0 → y ≠ p0 → ∃ k : Nat, (Perm.pow h k).toFun x = y

theorem Perm.pow_fix {n : Nat} (h : Perm n) (p0 : Fin n) (hfix : h.toFun p0 = p0) :
    ∀ k : Nat, (Perm.pow h k).toFun p0 = p0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    change h.toFun ((Perm.pow h k).toFun p0) = p0
    rw [ih, hfix]

theorem two_transitive_of_trans_and_cycle {n : Nat} (G : PermSubgroup n)
    (htrans : IsTransitive G) {h : Perm n} {p0 : Fin n}
    (hh : G.mem h) (hcyc : IsPointStabilizerCycle h p0) :
    IsTwoTransitive G := by
  intro a b c d hab hcd
  cases htrans a p0 with
  | intro g1 hg1 =>
    cases htrans c p0 with
    | intro g2 hg2 =>
      have hb' : g1.toFun b ≠ p0 := by
        intro heq
        have hba : g1.toFun b = g1.toFun a := by rw [heq, hg1.2]
        exact hab (g1.injective hba).symm
      have hd' : g2.toFun d ≠ p0 := by
        intro heq
        have hdc : g2.toFun d = g2.toFun c := by rw [heq, hg2.2]
        exact hcd (g2.injective hdc).symm
      cases hcyc.2 (g1.toFun b) (g2.toFun d) hb' hd' with
      | intro k hk =>
        let g := Perm.comp g2.inv (Perm.comp (Perm.pow h k) g1)
        refine ⟨g, ?_, ?_, ?_⟩
        · exact G.comp_mem (G.inv_mem hg2.1) (G.comp_mem (G.pow_mem hh k) hg1.1)
        · change g2.invFun ((Perm.pow h k).toFun (g1.toFun a)) = c
          rw [hg1.2, Perm.pow_fix h p0 hcyc.1 k, ← hg2.2, g2.left_inv]
        · change g2.invFun ((Perm.pow h k).toFun (g1.toFun b)) = d
          rw [hk, g2.left_inv]

/-- TEOREMA PRINCIPAL DE CERTIFICACIÓN: si G ≤ S_n es transitivo, contiene un
    (n-1)-ciclo y contiene al menos una trasposición, entonces G = S_n. -/
theorem jordan_Sn_criterion {n : Nat} (G : PermSubgroup n)
    (htrans : IsTransitive G)
    (hcyc : ∃ h p0, G.mem h ∧ IsPointStabilizerCycle h p0)
    (hswap0 : ∃ a b, a ≠ b ∧ G.mem (Perm.swap a b)) :
    ∀ f : Perm n, G.mem f := by
  have h2 : IsTwoTransitive G := by
    cases hcyc with
    | intro h hh =>
      cases hh with
      | intro p0 hp0 =>
        exact two_transitive_of_trans_and_cycle G htrans hp0.1 hp0.2
  have hall_swaps : ∀ x y : Fin n, G.mem (Perm.swap x y) := by
    intro x y
    by_cases hxy : x = y
    · rw [hxy, Perm.swap_self]
      exact G.id_mem
    · cases hswap0 with
      | intro a ha =>
        cases ha with
        | intro b hb =>
          cases h2 a b x y hb.1 hxy with
          | intro g hg =>
            have hconj := Perm.conj_swap g a b
            rw [hg.2.1, hg.2.2] at hconj
            rw [← hconj]
            exact G.comp_mem hg.1 (G.comp_mem hb.2 (G.inv_mem hg.1))
  exact all_mem_of_all_swaps G hall_swaps

-- ============================================================================
-- 5. Extracción de trasposición desde potencia impar (AL6ab7aa y AL6ab7ab)
-- ============================================================================

theorem Perm.two_cycle_pow {n : Nat} (σ : Perm n) (a b : Fin n)
    (hab : σ.toFun a = b) (hba : σ.toFun b = a) :
    ∀ k : Nat,
      ((Perm.pow σ (2 * k)).toFun a = a ∧ (Perm.pow σ (2 * k)).toFun b = b) ∧
      ((Perm.pow σ (2 * k + 1)).toFun a = b ∧ (Perm.pow σ (2 * k + 1)).toFun b = a) := by
  intro k
  induction k with
  | zero => exact ⟨⟨rfl, rfl⟩, ⟨hab, hba⟩⟩
  | succ k ih =>
    have heven : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have ha2 : (Perm.pow σ (2 * (k + 1))).toFun a = a := by
      rw [heven]
      change σ.toFun ((Perm.pow σ (2 * k + 1)).toFun a) = a
      rw [ih.2.1, hba]
    have hb2 : (Perm.pow σ (2 * (k + 1))).toFun b = b := by
      rw [heven]
      change σ.toFun ((Perm.pow σ (2 * k + 1)).toFun b) = b
      rw [ih.2.2, hab]
    have ha3 : (Perm.pow σ (2 * (k + 1) + 1)).toFun a = b := by
      change σ.toFun ((Perm.pow σ (2 * (k + 1))).toFun a) = b
      rw [ha2, hab]
    have hb3 : (Perm.pow σ (2 * (k + 1) + 1)).toFun b = a := by
      change σ.toFun ((Perm.pow σ (2 * (k + 1))).toFun b) = a
      rw [hb2, hba]
    exact ⟨⟨ha2, hb2⟩, ⟨ha3, hb3⟩⟩

/-- Si σ tiene un 2-ciclo (a b) y σ^(2k+1) fija todos los demás elementos,
    entonces σ^(2k+1) es exactamente la trasposición (a b). -/
theorem transposition_from_odd_power {n : Nat} (σ : Perm n) (a b : Fin n) (k : Nat)
    (hab : σ.toFun a = b) (hba : σ.toFun b = a)
    (hrest : ∀ x : Fin n, x ≠ a → x ≠ b → (Perm.pow σ (2 * k + 1)).toFun x = x) :
    Perm.pow σ (2 * k + 1) = Perm.swap a b := by
  apply Perm.ext
  intro x
  change (Perm.pow σ (2 * k + 1)).toFun x = swapFun a b x
  by_cases hxa : x = a
  · rw [hxa, swapFun_left]
    exact (Perm.two_cycle_pow σ a b hab hba k).2.1
  · by_cases hxb : x = b
    · rw [hxb, swapFun_right]
      exact (Perm.two_cycle_pow σ a b hab hba k).2.2
    · rw [swapFun_other hxa hxb]
      exact hrest x hxa hxb

/-- Corolario para AL6ab7aa (S_11, p = 11, tipo (1, 2, 3, 5) ⇒ σ^15 = swap). -/
theorem cert_S11_from_dedekind (G : PermSubgroup 11)
    (htrans : IsTransitive G)
    (hcyc10 : ∃ h p0, G.mem h ∧ IsPointStabilizerCycle h p0)
    (σ : Perm 11) (hσ : G.mem σ) (a b : Fin 11) (hne : a ≠ b)
    (hab : σ.toFun a = b) (hba : σ.toFun b = a)
    (hrest : ∀ x : Fin 11, x ≠ a → x ≠ b → (Perm.pow σ 15).toFun x = x) :
    ∀ f : Perm 11, G.mem f := by
  have hswap : Perm.pow σ 15 = Perm.swap a b :=
    transposition_from_odd_power σ a b 7 hab hba hrest
  apply jordan_Sn_criterion G htrans hcyc10
  refine ⟨a, b, hne, ?_⟩
  rw [← hswap]
  exact G.pow_mem hσ 15

/-- Corolario para AL6ab7ab (S_15, p = 163, tipo (2, 13) ⇒ σ^13 = swap). -/
theorem cert_S15_from_dedekind (G : PermSubgroup 15)
    (htrans : IsTransitive G)
    (hcyc14 : ∃ h p0, G.mem h ∧ IsPointStabilizerCycle h p0)
    (σ : Perm 15) (hσ : G.mem σ) (a b : Fin 15) (hne : a ≠ b)
    (hab : σ.toFun a = b) (hba : σ.toFun b = a)
    (hrest : ∀ x : Fin 15, x ≠ a → x ≠ b → (Perm.pow σ 13).toFun x = x) :
    ∀ f : Perm 15, G.mem f := by
  have hswap : Perm.pow σ 13 = Perm.swap a b :=
    transposition_from_odd_power σ a b 6 hab hba hrest
  apply jordan_Sn_criterion G htrans hcyc14
  refine ⟨a, b, hne, ?_⟩
  rw [← hswap]
  exact G.pow_mem hσ 13

end Origametry41.JordanSn

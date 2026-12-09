module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Finite.Perm
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.LinearDisjoint
public import «Lean Origami».TowerObstruction

/-!
# Cota de composición: `Gal(E/K) ≅ Sₙ` dentro de una torre de pasos `≤ D` fuerza `n ≤ D`

Teorema principal (`le_of_galois_perm_of_tower`): si `E/K` es de Galois finita, `E` está contenida
en el cuerpo `K(s)` de una torre `s` de pasos de grado `≤ D` (`TowerObstruction.IsTower K D s`) y
`Gal(E/K) ≅ Sₙ` con `n ≥ 5`, entonces `n ≤ D`.

Argumento.
* Sea `Kⱼ = K(s₀, …, sⱼ₋₁)`. Los fijadores `Hⱼ = Gal(E / E ⊓ Kⱼ) ≤ Gal(E/K)` forman una cadena
  con `H₀ = ⊤` y `Hₘ = ⊥` (porque `E ≤ Kₘ`).
* Como `E/K` es de Galois, `E` y `Kⱼ` son linealmente disjuntas sobre `E ⊓ Kⱼ`
  (`IntermediateField.LinearDisjoint.of_inf_eq_bot`); luego `[E ⊓ Kⱼ₊₁ : E ⊓ Kⱼ] ≤ [Kⱼ₊₁ : Kⱼ] ≤ D`,
  es decir `[Hⱼ : Hⱼ₊₁] ≤ D` (`relIndex_fixGrp_le`).
* La imagen `A` de `Aₙ` en `Gal(E/K)` es simple. Si `j` es el último índice con `A ≤ Hⱼ`, entonces
  `A ∩ Hⱼ₊₁` es propio en `A` de índice `≤ D`; por simplicidad `A` actúa fielmente sobre las clases
  (`card_le_factorial_index_of_isSimpleGroup`), luego `n!/2 = |A| ≤ D!`, que obliga a `n ≤ D`
  (`le_of_chain_alternating`).

Aplicación (OP 4.1). Con la cota del censo de axiomas de 2 pliegues (`twoFoldStepBoundSharp = 15`,
modelado), cualquier parámetro cuya clausura normal tenga grupo de Galois `Sₙ` con `n ≥ 5` y sea
construible por origami de 2 pliegues cumple `n ≤ 15`
(`twoFold_general_degree_bound_sharp`). Junto con la construcción de König–Nedrenco (`n = 7`), esto
da `7 ≤ n ≤ 15` para el OP 4.1 bajo dicha cota del censo.
-/

@[expose] public section

namespace Origametry41.CompositionBound

open Subgroup

/-- Un grupo finito simple `G` con un subgrupo propio `H` cumple `|G| ≤ [G : H]!`. -/
theorem card_le_factorial_index_of_isSimpleGroup {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] {H : Subgroup G} (hH : H ≠ ⊤) : Nat.card G ≤ H.index.factorial := by
  classical
  have hker : (MulAction.toPermHom G (G ⧸ H)).ker = H.normalCore :=
    (Subgroup.normalCore_eq_ker H).symm
  have hn : (MulAction.toPermHom G (G ⧸ H)).ker.Normal := inferInstance
  have hbot : (MulAction.toPermHom G (G ⧸ H)).ker = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (H := (MulAction.toPermHom G (G ⧸ H)).ker) with h | h
    · exact h
    · exfalso
      apply hH
      rw [hker] at h
      exact top_le_iff.mp (h ▸ H.normalCore_le)
  have hinj : Function.Injective (MulAction.toPermHom G (G ⧸ H)) :=
    (MonoidHom.ker_eq_bot_iff _).mp hbot
  calc Nat.card G ≤ Nat.card (Equiv.Perm (G ⧸ H)) := Nat.card_le_card_of_injective _ hinj
    _ = H.index.factorial := by rw [Nat.card_perm]; rfl

/-- Lema de índices. -/
theorem relIndex_le_of_le {G : Type*} [Group G] [Finite G] {A H H' : Subgroup G} (hA : A ≤ H)
    {D : ℕ} (hD : H'.relIndex H ≤ D) : H'.relIndex A ≤ D :=
  le_trans (Subgroup.relIndex_le_of_le_right hA
    (Subgroup.index_ne_zero_of_finite)) hD

theorem le_of_chain_alternating {G : Type*} [Group G] [Finite G] {H : ℕ → Subgroup G}
    {m D n : ℕ} (h0 : H 0 = ⊤) (hm : H m = ⊥)
    (hstep : ∀ j < m, (H (j + 1)).relIndex (H j) ≤ D)
    (A : Subgroup G) [IsSimpleGroup A] (hA : n.factorial / 2 ≤ Nat.card A) (hn : 5 ≤ n) :
    n ≤ D := by
  have hfac : 2 * (n.factorial / 2) = n.factorial :=
    Nat.mul_div_cancel' (Nat.dvd_factorial (by norm_num) (by omega))
  have h120 : 120 ≤ n.factorial := by
    calc 120 = (5).factorial := by decide
      _ ≤ n.factorial := Nat.factorial_le hn
  have hAcard : 2 ≤ Nat.card A := by omega
  have hnot : ¬ A ≤ H m := by
    intro h
    rw [hm, le_bot_iff] at h
    subst h
    simp at hAcard
  classical
  have hex : ∃ k, ¬ A ≤ H k := ⟨m, hnot⟩
  set k := Nat.find hex with hk
  have hk1 : ¬ A ≤ H k := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h; apply hk1; rw [h, h0]; exact le_top
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hAj : A ≤ H j := by
    by_contra hc
    exact Nat.find_min hex (show j < k by omega) hc
  have hkm : k ≤ m := Nat.find_min' hex hnot
  have hjm : j < m := by omega
  rw [hj] at hk1
  have hidx : ((H (j + 1)).subgroupOf A).index ≤ D :=
    relIndex_le_of_le hAj (hstep j hjm)
  have hprop : (H (j + 1)).subgroupOf A ≠ ⊤ := by
    intro h
    apply hk1
    intro x hx
    have : (⟨x, hx⟩ : A) ∈ (H (j + 1)).subgroupOf A := by rw [h]; trivial
    exact this
  have hcard := card_le_factorial_index_of_isSimpleGroup hprop
  have h2 : Nat.card A ≤ D.factorial :=
    hcard.trans (Nat.factorial_le hidx)
  by_contra hlt
  push Not at hlt
  have h3 : (D + 1).factorial ≤ n.factorial := Nat.factorial_le hlt
  rw [Nat.factorial_succ] at h3
  have hDpos : 0 < D.factorial := Nat.factorial_pos D
  have : n.factorial ≤ 2 * D.factorial := by omega
  rcases Nat.lt_or_ge D 2 with hD | hD
  · interval_cases D <;> simp at this <;> omega
  · nlinarith

/-! ### Parte de cuerpos -/

section Fields

open IntermediateField Module

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- Disjunción lineal sobre `E ⊓ L` (con `E/K` de Galois): para `C ≤ E` con `E ⊓ L ≤ C`,
`[C ⊔ L : K]·[E ⊓ L : K] = [C : K]·[L : K]`. -/
theorem finrank_sup_mul_finrank_inf
    (E L C : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E]
    [FiniteDimensional K L] (hC : C ≤ E) (hFC : E ⊓ L ≤ C) :
    finrank K ↥(C ⊔ L) * finrank K ↥(E ⊓ L) = finrank K C * finrank K L := by
  set F : IntermediateField K Ω := E ⊓ L with hF
  have hFE : F ≤ E := inf_le_left
  have hFL : F ≤ L := inf_le_right
  let Eb : IntermediateField F Ω := extendScalars hFE
  let Lb : IntermediateField F Ω := extendScalars hFL
  let Cb : IntermediateField F Ω := extendScalars hFC
  have hgal : IsGalois F Eb := by
    have : IsGalois K Eb := inferInstanceAs (IsGalois K E)
    exact IsGalois.tower_top_of_isGalois K F Eb
  have hfd : FiniteDimensional F Eb := by
    have : FiniteDimensional K Eb := inferInstanceAs (FiniteDimensional K E)
    exact Module.Finite.of_restrictScalars_finite K F Eb
  have hfdL : FiniteDimensional F Lb := by
    have : FiniteDimensional K Lb := inferInstanceAs (FiniteDimensional K L)
    exact Module.Finite.of_restrictScalars_finite K F Lb
  have hinf : Eb ⊓ Lb = ⊥ := by
    ext x
    rw [IntermediateField.mem_inf, IntermediateField.mem_bot]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, ⟨h1, h2⟩⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y.2.1, y.2.2⟩
  have hld : Eb.LinearDisjoint Lb := LinearDisjoint.of_inf_eq_bot hinf
  have hCb : Cb ≤ Eb := hC
  have hld2 : Cb.LinearDisjoint Lb := hld.of_le_left hCb
  have h1 := hld2.finrank_sup
  have e1 := Module.finrank_mul_finrank K F ↥(Cb ⊔ Lb)
  have e2 := Module.finrank_mul_finrank K F Cb
  have e3 := Module.finrank_mul_finrank K F Lb
  have hs : Cb ⊔ Lb = extendScalars (le_sup_of_le_left hFC : F ≤ C ⊔ L) :=
    extendScalars_sup hFC hFL
  have e1' : finrank K ↥(Cb ⊔ Lb) = finrank K ↥(C ⊔ L) := by rw [hs]; rfl
  have e2' : finrank K ↥Cb = finrank K C := rfl
  have e3' : finrank K ↥Lb = finrank K L := rfl
  rw [← e1', ← e2', ← e3', ← e1, ← e2, ← e3, h1]
  ring

/-- Subgrupo de `Gal(E/K)` que fija `E ⊓ L`. -/
noncomputable def fixGrp (E L : IntermediateField K Ω) : Subgroup (E ≃ₐ[K] E) :=
  ((E ⊓ L).restrict (inf_le_left : E ⊓ L ≤ E)).fixingSubgroup

theorem fixGrp_index (E L : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E] :
    (fixGrp E L).index = finrank K ↥(E ⊓ L) := by
  unfold fixGrp
  rw [← finrank_eq_fixingSubgroup_index]
  exact (restrictAlgEquiv (inf_le_left : E ⊓ L ≤ E)).toLinearEquiv.finrank_eq.symm

theorem fixGrp_anti (E : IntermediateField K Ω) {L L' : IntermediateField K Ω} (h : L ≤ L') :
    fixGrp E L' ≤ fixGrp E L := by
  apply IntermediateField.fixingSubgroup_le
  intro x hx
  rw [mem_restrict] at hx ⊢
  exact ⟨hx.1, h hx.2⟩

/-- Cota del índice relativo de dos fijadores consecutivos. -/
theorem relIndex_fixGrp_le (E L L' : IntermediateField K Ω) [FiniteDimensional K E]
    [IsGalois K E] [FiniteDimensional K L] [FiniteDimensional K L'] (hLL' : L ≤ L') {D : ℕ}
    (hdeg : finrank K L' ≤ finrank K L * D) :
    (fixGrp E L').relIndex (fixGrp E L) ≤ D := by
  set C : IntermediateField K Ω := E ⊓ L' with hCdef
  have hC : C ≤ E := inf_le_left
  have hFC : E ⊓ L ≤ C := inf_le_inf_left _ hLL'
  have key := finrank_sup_mul_finrank_inf E L C hC hFC
  have hrel := Subgroup.relIndex_mul_index (fixGrp_anti E hLL')
  rw [fixGrp_index, fixGrp_index] at hrel
  have hsup : finrank K ↥(C ⊔ L) ≤ finrank K L' :=
    finrank_le_of_le_right (sup_le inf_le_right hLL')
  have : FiniteDimensional K ↥(E ⊓ L) :=
    let hle : E ⊓ L ≤ E := inf_le_left
    Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion_injective hle)
  have hpos : 0 < finrank K ↥(E ⊓ L) := finrank_pos
  have hposL : 0 < finrank K L := finrank_pos
  have h1 : finrank K C * finrank K L ≤ finrank K L * D * finrank K ↥(E ⊓ L) := by
    rw [← key]
    calc finrank K ↥(C ⊔ L) * finrank K ↥(E ⊓ L)
        ≤ finrank K L' * finrank K ↥(E ⊓ L) := Nat.mul_le_mul_right _ (hsup)
      _ ≤ finrank K L * D * finrank K ↥(E ⊓ L) := Nat.mul_le_mul_right _ hdeg
  have h2 : finrank K C ≤ D * finrank K ↥(E ⊓ L) := by
    have : finrank K C * finrank K L ≤ (D * finrank K ↥(E ⊓ L)) * finrank K L := by
      calc finrank K C * finrank K L ≤ finrank K L * D * finrank K ↥(E ⊓ L) := h1
        _ = (D * finrank K ↥(E ⊓ L)) * finrank K L := by ring
    exact Nat.le_of_mul_le_mul_right this hposL
  rw [← hrel] at h2
  have h3 : (fixGrp E L').relIndex (fixGrp E L) * finrank K ↥(E ⊓ L) ≤
      D * finrank K ↥(E ⊓ L) := h2
  exact Nat.le_of_mul_le_mul_right h3 hpos

/-- Paso `j` de una torre sobre un conjunto base `S`: `s[j]` es un paso `≤ D` sobre
`K(S ∪ take j s)`. -/
theorem stepOK_take {D : ℕ} :
    ∀ (s : List Ω) (S : Set Ω), TowerObstruction.IsTowerOver K D S s →
      ∀ (j : ℕ) (hj : j < s.length),
        TowerObstruction.StepOK (adjoin K (S ∪ {y | y ∈ s.take j})) D s[j]
  | [], _, _, j, hj => by simp at hj
  | a :: l, S, ⟨h1, h2⟩, 0, _ => by
    simpa using h1
  | a :: l, S, ⟨h1, h2⟩, j + 1, hj => by
    have := stepOK_take l (insert a S) h2 j (by simpa using hj)
    have hset : insert a S ∪ {y | y ∈ l.take j} = S ∪ {y | y ∈ (a :: l).take (j + 1)} := by
      ext y
      simp only [List.take_succ_cons, List.mem_cons, Set.mem_union, Set.mem_insert_iff,
        Set.mem_ofPred_eq]
      tauto
    rw [← hset]
    simpa using this

omit [Field Ω] in
/-- Conjunto de los primeros `j + 1` elementos. -/
theorem take_succ_set (s : List Ω) (j : ℕ) (hj : j < s.length) :
    {y | y ∈ s.take (j + 1)} = insert s[j] {y | y ∈ s.take j} := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj]
  ext y
  simp only [List.mem_append, Option.toList_some, List.mem_singleton, Set.mem_insert_iff,
    Set.mem_ofPred_eq]
  tauto

/-- Si `E/K` es de Galois finita, `E` está contenida en el cuerpo de una torre de pasos de grado
`≤ D` y `Gal(E/K) ≅ Sₙ` con `n ≥ 5`, entonces `n ≤ D`. -/
theorem le_of_galois_perm_of_tower {E : IntermediateField K Ω} [FiniteDimensional K E]
    [IsGalois K E] {D n : ℕ} {s : List Ω} (hs : TowerObstruction.IsTower K D s)
    (hE : E ≤ IntermediateField.adjoin K {y | y ∈ s}) (hn : 5 ≤ n)
    (e : (E ≃ₐ[K] E) ≃* Equiv.Perm (Fin n)) : n ≤ D := by
  classical
  have hint : ∀ y ∈ s, IsIntegral K y :=
    TowerObstruction.isIntegral_of_isTowerOver s ∅ (by simp) hs
  set Kj : ℕ → IntermediateField K Ω := fun j => adjoin K {y | y ∈ s.take j} with hKj
  have hfd : ∀ j, FiniteDimensional K (Kj j) := by
    intro j
    have : Finite ↥{y | y ∈ s.take j} := (List.finite_toSet _).to_subtype
    exact IntermediateField.finiteDimensional_adjoin
      (fun y hy => hint y (List.mem_of_mem_take hy))
  have hstep := stepOK_take (D := D) s ∅ hs
  have hKj0 : Kj 0 = ⊥ := by simp [hKj]
  have hKjS : ∀ j (hj : j < s.length), Kj (j + 1) = adjoin K (insert s[j] {y | y ∈ s.take j}) := by
    intro j hj
    simp only [hKj]
    rw [take_succ_set s j hj]
  have h0 : fixGrp E (Kj 0) = ⊤ := by
    rw [← Subgroup.index_eq_one, fixGrp_index, hKj0, inf_bot_eq, IntermediateField.finrank_bot]
  have hm : fixGrp E (Kj s.length) = ⊥ := by
    have hr : (E ⊓ Kj s.length).restrict (inf_le_left : E ⊓ Kj s.length ≤ E) = ⊤ := by
      ext x
      rw [mem_restrict]
      simp only [IntermediateField.mem_top, iff_true]
      refine ⟨x.2, ?_⟩
      have := hE x.2
      simpa [hKj] using this
    unfold fixGrp
    rw [hr, IntermediateField.fixingSubgroup_top]
  have hstepG : ∀ j < s.length, (fixGrp E (Kj (j + 1))).relIndex (fixGrp E (Kj j)) ≤ D := by
    intro j hj
    have hso := stepOK_take (D := D) s ∅ hs j hj
    rw [Set.empty_union] at hso
    have hdeg : finrank K (Kj (j + 1)) ≤ finrank K (Kj j) * D := by
      rw [hKjS j hj, TowerObstruction.finrank_insert _ hso.1]
      exact Nat.mul_le_mul_left _ hso.2
    have hle : Kj j ≤ Kj (j + 1) := by
      apply IntermediateField.adjoin.mono
      rw [take_succ_set s j hj]
      exact Set.subset_insert _ _
    have := hfd j
    have := hfd (j + 1)
    exact relIndex_fixGrp_le E (Kj j) (Kj (j + 1)) hle hdeg
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hsimple : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (by simpa using hn)
  set A : Subgroup (E ≃ₐ[K] E) := (alternatingGroup (Fin n)).map e.symm.toMonoidHom with hA
  let φ : alternatingGroup (Fin n) ≃* A :=
    (alternatingGroup (Fin n)).equivMapOfInjective e.symm.toMonoidHom e.symm.injective
  have : IsSimpleGroup A := φ.symm.isSimpleGroup
  have hcard : Nat.card A = n.factorial / 2 := by
    rw [← Nat.card_congr φ.toEquiv, nat_card_alternatingGroup]
    simp
  exact le_of_chain_alternating (H := fun j => fixGrp E (Kj j)) (m := s.length) h0 hm hstepG A
    hcard.ge hn

end Fields

section Origami

open IntermediateField

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

/-- Cota afinada por el censo de los 489 axiomas de 2 pliegues (2FAs): cada 2FA tiene a lo sumo
15 soluciones, y las combinaciones separables son pasos de 1 pliegue de grado `≤ 3`. Por tanto
todo número construible con origami de 2 pliegues sobre `K` está en `InTower K 15`. Esto es un
modelado, no un teorema. -/
def twoFoldStepBoundSharp : ℕ := 15

/-- Si `x ∈ InTower K 15` y la clausura normal de `K⟮x⟯` es de Galois finita con grupo `Sₙ`
(`n ≥ 5`), entonces `n ≤ 15`. -/
theorem twoFold_general_degree_bound_sharp {x : Ω}
    (hx : TowerObstruction.InTower K twoFoldStepBoundSharp x) {n : ℕ} (hn : 5 ≤ n)
    [IsGalois K (normalClosure K K⟮x⟯ Ω)] [FiniteDimensional K (normalClosure K K⟮x⟯ Ω)]
    (e : (normalClosure K K⟮x⟯ Ω ≃ₐ[K] normalClosure K K⟮x⟯ Ω) ≃* Equiv.Perm (Fin n)) :
    n ≤ 15 := by
  obtain ⟨s, hs, hxs⟩ := hx
  obtain ⟨t, ht, hle⟩ := TowerObstruction.exists_tower_normalClosure_le hs hxs
  exact le_of_galois_perm_of_tower ht hle hn e

end Origami

end Origametry41.CompositionBound

end

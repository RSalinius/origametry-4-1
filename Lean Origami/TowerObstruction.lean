module

public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.Extension
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Obstrucción por torres de pasos acotados (grado y grupo de Galois)

Marco. Sea `K` un cuerpo y `E ⊇ K` algebraicamente cerrado. Una *torre de pasos `≤ D`* es una
lista `s = [s₀, s₁, …]` de elementos de `E` tal que cada `sᵢ` es entero sobre
`K(s₀, …, sᵢ₋₁)` y su polinomio mínimo sobre ese cuerpo tiene grado `≤ D`
(`IsTower K D s`). Un número `x` es *alcanzable* (`InTower K D x`) si `x ∈ K(s)` para alguna torre.

Idea. Por la ley de la torre, el grado `[K(s) : K]` es un producto de grados de paso `≤ D`,
luego todo primo que lo divide es `≤ D` (`prime_le_of_dvd_finrank_tower`). Además la clase de
torres es estable por monotonía en la base, concatenación y conjugación por `K`-morfismos, y
por tanto la clausura normal de `K(x)` en `E` cae dentro de una torre
(`exists_tower_normalClosure_le`). De aquí:

* `prime_le_of_inTower`: si `x` está en una torre de pasos `≤ D`, todo primo `p` que divide
  `[normalClosure K K⟮x⟯ E : K]` cumple `p ≤ D`. Basta, pues, un primo `p > D` en ese grado.
* Obstrucción por grado: `p ∣ [K(x) : K]` con `p > D` (`not_inTower_of_prime_dvd_degree`),
  pues `K(x) ≤ normalClosure`.
* Obstrucción por grupo de Galois: si `[normalClosure : K] = n!` (grupo de Galois `Sₙ`), todo
  primo `p ≤ n` con `p > D` obstruye (`not_inTower_of_factorial`).

Capa de origami (modelada, no demostrada aquí). Alperin y Lang, "One-, Two-, and Multi-Fold
Origami Axioms", prueban (con bases de Gröbner en Magma) que cada axioma de 2 pliegues tiene a
lo sumo 21 soluciones; los de 1 pliegue dan grado `≤ 3`. Se modela esto como
`twoFoldStepBound = 21`. Las aplicaciones `case7_obstructed` y `al6ab5a7b_s0_obstructed` son
condicionales: su hipótesis (grado 215 / grupo `S₂₁₅` para el caso 7, grupo `S₁₃₂` para
AL6ab5a7b) procede de cálculos exactos en `scripts/` (certificados de Dedekind).

Salvedad. Estos resultados obstruyen que los PARÁMETROS de un corte concreto sean construibles
con origami de 2 pliegues sobre `K`; no demuestran que la óctica sea irresoluble por origami.

Nota: no se exige `[CharZero K]`, que no se necesita en las pruebas.
-/

@[expose] public section

namespace Origametry41.TowerObstruction

open Polynomial IntermediateField Module

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Un paso: `a` entero sobre `F` con polinomio mínimo de grado `≤ D`. -/
def StepOK (F : IntermediateField K E) (D : ℕ) (a : E) : Prop :=
  IsIntegral F a ∧ (minpoly F a).natDegree ≤ D

/-- Caracterización polinómica de un paso: existe un mónico de grado `≤ D` con coeficientes en `F`
que anula `a`. -/
theorem stepOK_iff (F : IntermediateField K E) (D : ℕ) (a : E) :
    StepOK F D a ↔ ∃ P : E[X], P.Monic ∧ P.natDegree ≤ D ∧ (∀ n, P.coeff n ∈ F) ∧
      P.eval a = 0 := by
  constructor
  · rintro ⟨hi, hd⟩
    refine ⟨(minpoly F a).map (algebraMap F E), (minpoly.monic hi).map _, ?_, ?_, ?_⟩
    · rwa [Polynomial.natDegree_map]
    · intro n
      rw [Polynomial.coeff_map]
      exact ((minpoly F a).coeff n).2
    · rw [Polynomial.eval_map, ← Polynomial.aeval_def]
      exact minpoly.aeval F a
  · rintro ⟨P, hm, hd, hc, he⟩
    have hl : P ∈ Polynomial.lifts (algebraMap F E) :=
      (Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hc n⟩, rfl⟩
    obtain ⟨Q, hQ⟩ := Polynomial.mem_lifts _ |>.1 hl
    have hQm : Q.Monic := Polynomial.monic_of_injective (algebraMap F E).injective (hQ ▸ hm)
    have hQa : Polynomial.aeval a Q = 0 := by
      rw [← hQ, Polynomial.eval_map, ← Polynomial.aeval_def] at he
      exact he
    have hint : IsIntegral F a := ⟨Q, hQm, hQa⟩
    refine ⟨hint, ?_⟩
    have h1 := minpoly.min F a hQm hQa
    have h2 := Polynomial.natDegree_le_natDegree h1
    have h3 : Q.natDegree = P.natDegree := by
      rw [← hQ, Polynomial.natDegree_map]
    omega

variable (K) in
/-- Torre sobre el conjunto base `S`. -/
def IsTowerOver (D : ℕ) : Set E → List E → Prop
  | _, [] => True
  | S, a :: l => StepOK (IntermediateField.adjoin K S) D a ∧ IsTowerOver D (insert a S) l

variable (K) in
/-- Torre de pasos de grado `≤ D`. -/
def IsTower (D : ℕ) (s : List E) : Prop := IsTowerOver K D (∅ : Set E) s

variable (K) in
/-- `x` está en una torre de pasos `≤ D`. -/
def InTower (D : ℕ) (x : E) : Prop :=
  ∃ s : List E, IsTower K D s ∧ x ∈ IntermediateField.adjoin K {y | y ∈ s}

/-- Monotonía en el conjunto base. -/
theorem isTowerOver_mono {D : ℕ} :
    ∀ (l : List E) {S S' : Set E}, S ⊆ S' → IsTowerOver K D S l → IsTowerOver K D S' l
  | [], _, _, _, _ => trivial
  | a :: l, S, S', h, ⟨h1, h2⟩ => by
    refine ⟨?_, isTowerOver_mono l (Set.insert_subset_insert h) h2⟩
    obtain ⟨P, hm, hd, hc, he⟩ := (stepOK_iff _ _ _).1 h1
    exact (stepOK_iff _ _ _).2 ⟨P, hm, hd,
      fun n => IntermediateField.adjoin.mono K S S' h (hc n), he⟩

/-- Concatenación de torres. -/
theorem isTowerOver_append {D : ℕ} :
    ∀ (t s : List E) {S : Set E}, IsTowerOver K D S t →
      IsTowerOver K D (S ∪ {y | y ∈ t}) s → IsTowerOver K D S (t ++ s)
  | [], s, S, _, h => by
    simpa using h
  | a :: t, s, S, ⟨h1, h2⟩, h => by
    refine ⟨h1, isTowerOver_append t s h2 ?_⟩
    have : S ∪ {y | y ∈ a :: t} = insert a S ∪ {y | y ∈ t} := by
      ext y; simp; tauto
    rwa [this] at h

/-- Concatenación de torres (base vacía). -/
theorem isTower_append {D : ℕ} {t s : List E} (ht : IsTower K D t) (hs : IsTower K D s) :
    IsTower K D (t ++ s) :=
  isTowerOver_append t s ht (isTowerOver_mono s (Set.empty_subset _) hs)

/-- Grado de una adjunción simple sobre `K(S)`. -/
theorem finrank_insert (S : Set E) {a : E} (hi : IsIntegral (IntermediateField.adjoin K S) a) :
    finrank K (IntermediateField.adjoin K (insert a S)) =
      finrank K (IntermediateField.adjoin K S) *
        (minpoly (IntermediateField.adjoin K S) a).natDegree := by
  set F := IntermediateField.adjoin K S with hF
  have h1 : (IntermediateField.adjoin F {a}).restrictScalars K =
      IntermediateField.adjoin K (insert a S) := by
    rw [IntermediateField.restrictScalars_adjoin, hF, ← IntermediateField.adjoin_insert_adjoin,
      Set.union_comm, ← Set.insert_eq]
  rw [← h1, ← IntermediateField.adjoin.finrank hi]
  exact (Module.finrank_mul_finrank K F (IntermediateField.adjoin F {a})).symm

/-- Aritmética de la torre: un primo que divide el grado final es `≤ D` o divide el inicial. -/
theorem prime_dvd_finrank_towerOver {D p : ℕ} (hp : p.Prime) :
    ∀ (l : List E) (S : Set E), IsTowerOver K D S l →
      p ∣ finrank K (IntermediateField.adjoin K (S ∪ {y | y ∈ l})) →
      p ≤ D ∨ p ∣ finrank K (IntermediateField.adjoin K S)
  | [], S, _, h => by
    right
    have : S ∪ {y | y ∈ ([] : List E)} = S := by ext; simp
    rwa [this] at h
  | a :: l, S, ⟨⟨hi, hd⟩, h2⟩, h => by
    have hset : S ∪ {y | y ∈ a :: l} = insert a S ∪ {y | y ∈ l} := by
      ext y; simp; tauto
    rw [hset] at h
    rcases prime_dvd_finrank_towerOver hp l _ h2 h with h3 | h3
    · exact Or.inl h3
    · rw [finrank_insert S hi] at h3
      rcases hp.dvd_mul.1 h3 with h4 | h4
      · exact Or.inr h4
      · left
        exact (Nat.le_of_dvd (minpoly.natDegree_pos hi) h4).trans hd

/-- Lema (a): todo primo que divide `[K(s) : K]` es `≤ D`. -/
theorem prime_le_of_dvd_finrank_tower {D : ℕ} {s : List E} (hs : IsTower K D s) {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ finrank K (IntermediateField.adjoin K {y | y ∈ s})) : p ≤ D := by
  have := prime_dvd_finrank_towerOver (K := K) (D := D) hp s ∅ hs (by
    have : (∅ ∪ {y | y ∈ s} : Set E) = {y | y ∈ s} := by ext; simp
    rwa [this])
  rcases this with h | h
  · exact h
  · rw [IntermediateField.adjoin_empty, IntermediateField.finrank_bot] at h
    exact absurd h hp.not_dvd_one

/-- Los elementos de una torre son enteros sobre `K`. -/
theorem isIntegral_of_isTowerOver {D : ℕ} :
    ∀ (l : List E) (S : Set E), (∀ y ∈ S, IsIntegral K y) → IsTowerOver K D S l →
      ∀ y ∈ l, IsIntegral K y
  | [], _, _, _, y, hy => by simp at hy
  | a :: l, S, hS, ⟨⟨hi, _⟩, h2⟩, y, hy => by
    have hA : Algebra.IsIntegral K (IntermediateField.adjoin K S) :=
      ⟨fun z => (IntermediateField.isAlgebraic_adjoin hS).isAlgebraic z |>.isIntegral⟩
    have ha : IsIntegral K a := isIntegral_trans (R := K)
      (A := IntermediateField.adjoin K S) a hi
    have hS' : ∀ z ∈ insert a S, IsIntegral K z := by
      intro z hz
      rcases hz with rfl | hz
      · exact ha
      · exact hS z hz
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ha
    · exact isIntegral_of_isTowerOver l _ hS' h2 y hy

section Conj

variable {A : IntermediateField K E} (τ : A →ₐ[K] E)

open Classical in
/-- Extensión total de `τ : A →ₐ[K] E` a una función `E → E` (identidad fuera de `A`). -/
noncomputable def extFn (y : E) : E := if h : y ∈ A then τ ⟨y, h⟩ else y

theorem extFn_eq {y : E} (h : y ∈ A) : extFn τ y = τ ⟨y, h⟩ := by
  simp [extFn, h]

theorem extFn_add {x y : E} (hx : x ∈ A) (hy : y ∈ A) :
    extFn τ (x + y) = extFn τ x + extFn τ y := by
  rw [extFn_eq τ (add_mem hx hy), extFn_eq τ hx, extFn_eq τ hy]
  exact map_add τ (⟨x, hx⟩ : A) ⟨y, hy⟩

theorem extFn_mul {x y : E} (hx : x ∈ A) (hy : y ∈ A) :
    extFn τ (x * y) = extFn τ x * extFn τ y := by
  rw [extFn_eq τ (mul_mem hx hy), extFn_eq τ hx, extFn_eq τ hy]
  exact map_mul τ (⟨x, hx⟩ : A) ⟨y, hy⟩

theorem extFn_inv {x : E} (hx : x ∈ A) : extFn τ x⁻¹ = (extFn τ x)⁻¹ := by
  rw [extFn_eq τ (inv_mem hx), extFn_eq τ hx]
  exact map_inv₀ τ (⟨x, hx⟩ : A)

theorem extFn_algebraMap (r : K) : extFn τ (algebraMap K E r) = algebraMap K E r := by
  rw [extFn_eq τ (A.algebraMap_mem r)]
  exact τ.commutes r

theorem extFn_mem_adjoin {S : Set E} (hS : S ⊆ (A : Set E)) {z : E}
    (hz : z ∈ IntermediateField.adjoin K S) :
    z ∈ A ∧ extFn τ z ∈ IntermediateField.adjoin K (extFn τ '' S) := by
  have hA : IntermediateField.adjoin K S ≤ A := IntermediateField.adjoin_le_iff.2 hS
  refine ⟨hA hz, ?_⟩
  refine IntermediateField.adjoin_induction K
    (motive := fun z _ => extFn τ z ∈ IntermediateField.adjoin K (extFn τ '' S))
    ?_ ?_ ?_ ?_ ?_ hz
  · intro x hx
    exact IntermediateField.subset_adjoin K _ ⟨x, hx, rfl⟩
  · intro r
    rw [extFn_algebraMap]
    exact IntermediateField.algebraMap_mem _ _
  · intro x y hx hy ihx ihy
    rw [extFn_add τ (hA hx) (hA hy)]
    exact add_mem ihx ihy
  · intro x hx ihx
    rw [extFn_inv τ (hA hx)]
    exact inv_mem ihx
  · intro x y hx hy ihx ihy
    rw [extFn_mul τ (hA hx) (hA hy)]
    exact mul_mem ihx ihy

/-- Lema (c): conjugación de torres por un `K`-morfismo `τ : A → E` (vía `extFn τ`). -/
theorem isTowerOver_map {D : ℕ} :
    ∀ (l : List E) (S : Set E), S ⊆ (A : Set E) → (∀ y ∈ l, y ∈ A) → IsTowerOver K D S l →
      IsTowerOver K D (extFn τ '' S) (l.map (extFn τ))
  | [], _, _, _, _ => trivial
  | a :: l, S, hS, hl, ⟨h1, h2⟩ => by
    have haA : a ∈ A := hl a (by simp)
    have hA : IntermediateField.adjoin K S ≤ A := IntermediateField.adjoin_le_iff.2 hS
    rw [List.map_cons]
    refine ⟨?_, ?_⟩
    · obtain ⟨P, hm, hd, hc, he⟩ := (stepOK_iff _ _ _).1 h1
      have hlift : P ∈ Polynomial.lifts (algebraMap A E) :=
        (Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hA (hc n)⟩, rfl⟩
      obtain ⟨Q, hQ⟩ := Polynomial.mem_lifts _ |>.1 hlift
      have hQm : Q.Monic := Polynomial.monic_of_injective (algebraMap A E).injective (hQ ▸ hm)
      refine (stepOK_iff _ _ _).2 ⟨Q.map (τ : A →+* E), hQm.map _, ?_, ?_, ?_⟩
      · have h3 : Q.natDegree = P.natDegree := by rw [← hQ, Polynomial.natDegree_map]
        rw [Polynomial.natDegree_map]
        omega
      · intro n
        rw [Polynomial.coeff_map]
        have hq : ((Q.coeff n : A) : E) = P.coeff n := by
          rw [← hQ, Polynomial.coeff_map]; rfl
        have := (extFn_mem_adjoin τ hS (hq ▸ hc n : ((Q.coeff n : A) : E) ∈ _)).2
        rw [extFn_eq τ (Q.coeff n).2] at this
        exact this
      · rw [extFn_eq τ haA, Polynomial.eval_map]
        have e1 := Polynomial.eval₂_at_apply (τ : A →+* E) (⟨a, haA⟩ : A) (p := Q)
        have e2 := Polynomial.eval₂_at_apply (algebraMap A E) (⟨a, haA⟩ : A) (p := Q)
        have e3 : Polynomial.eval₂ (algebraMap A E) a Q = 0 := by
          rw [← Polynomial.eval_map, hQ]; exact he
        have e4 : Polynomial.eval (⟨a, haA⟩ : A) Q = 0 := by
          apply (algebraMap A E).injective
          rw [map_zero, ← e2]; exact e3
        change Polynomial.eval₂ (τ : A →+* E) ((τ : A →+* E) ⟨a, haA⟩) Q = 0
        rw [e1, e4, map_zero]
    · have hS' : insert a S ⊆ (A : Set E) := Set.insert_subset haA hS
      have := isTowerOver_map l (insert a S) hS' (fun y hy => hl y (by simp [hy])) h2
      rwa [Set.image_insert_eq] at this

end Conj

/-- Lema (d): la clausura normal de `K⟮x⟯` está contenida en el cuerpo de una torre de pasos `≤ D`. -/
theorem exists_tower_normalClosure_le [IsAlgClosed E] {D : ℕ} {x : E} {s : List E}
    (hs : IsTower K D s) (hx : x ∈ IntermediateField.adjoin K {y | y ∈ s}) :
    ∃ t : List E, IsTower K D t ∧
      normalClosure K K⟮x⟯ E ≤ IntermediateField.adjoin K {y | y ∈ t} := by
  have hint : ∀ y ∈ s, IsIntegral K y := isIntegral_of_isTowerOver s ∅ (by simp) hs
  have hSint : ∀ y ∈ ({y | y ∈ s} : Set E), IsIntegral K y := fun y hy => hint y hy
  set A := IntermediateField.adjoin K {y | y ∈ s} with hAdef
  have hAint : Algebra.IsIntegral K A :=
    ⟨fun z => (IntermediateField.isAlgebraic_adjoin hSint).isAlgebraic z |>.isIntegral⟩
  have hxi : IsIntegral K x := by
    simpa using (hAint.isIntegral ⟨x, hx⟩).map A.val
  have : FiniteDimensional K K⟮x⟯ := IntermediateField.adjoin.finiteDimensional hxi
  have hL : K⟮x⟯ ≤ A := (IntermediateField.adjoin_simple_le_iff).2 hx
  have : Finite (K⟮x⟯ →ₐ[K] E) := inferInstance
  have : Fintype (K⟮x⟯ →ₐ[K] E) := Fintype.ofFinite _
  have hex : ∀ f : K⟮x⟯ →ₐ[K] E, ∃ φ : A →ₐ[K] E, φ.comp (IntermediateField.inclusion hL) = f :=
    fun f => IntermediateField.exists_algHom_adjoin_of_splits
      (fun y hy => ⟨hSint y hy, IsAlgClosed.splits _⟩) f hL
  choose τ hτ using hex
  have hsub : ({y | y ∈ s} : Set E) ⊆ (A : Set E) := IntermediateField.subset_adjoin K _
  have hsingle : ∀ f : K⟮x⟯ →ₐ[K] E, ∃ t : List E, IsTower K D t ∧
      f.fieldRange ≤ IntermediateField.adjoin K {y | y ∈ t} := by
    intro f
    refine ⟨s.map (extFn (τ f)), ?_, ?_⟩
    · have := isTowerOver_map (τ f) s ∅ (Set.empty_subset _) (fun y hy => hsub hy) hs
      rwa [Set.image_empty] at this
    · rintro z ⟨w, rfl⟩
      have hw : (w : E) ∈ A := hL w.2
      have h1 := (extFn_mem_adjoin (τ f) hsub hw).2
      have h2 : extFn (τ f) (w : E) = f w := by
        rw [extFn_eq (τ f) hw]
        exact congrArg (fun g => g w) (hτ f)
      have h3 : ({y | y ∈ s.map (extFn (τ f))} : Set E) = extFn (τ f) '' {y | y ∈ s} := by
        ext y; simp [List.mem_map]
      rw [h3]
      exact (show f.toRingHom w = f w from rfl) ▸ h2 ▸ h1
  have hall : ∀ ℓ : List (K⟮x⟯ →ₐ[K] E), ∃ t : List E, IsTower K D t ∧
      ∀ f ∈ ℓ, f.fieldRange ≤ IntermediateField.adjoin K {y | y ∈ t} := by
    intro ℓ
    induction ℓ with
    | nil => exact ⟨[], trivial, by simp⟩
    | cons f ℓ ih =>
      obtain ⟨t1, ht1, hf1⟩ := hsingle f
      obtain ⟨t2, ht2, hf2⟩ := ih
      refine ⟨t1 ++ t2, isTower_append ht1 ht2, ?_⟩
      intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · refine hf1.trans (IntermediateField.adjoin.mono K _ _ ?_)
        intro y hy
        simp only [Set.mem_ofPred_eq, List.mem_append] at hy ⊢
        tauto
      · refine (hf2 g hg).trans (IntermediateField.adjoin.mono K _ _ ?_)
        intro y hy
        simp only [Set.mem_ofPred_eq, List.mem_append] at hy ⊢
        tauto
  obtain ⟨t, ht, hft⟩ := hall (Finset.univ : Finset (K⟮x⟯ →ₐ[K] E)).toList
  refine ⟨t, ht, ?_⟩
  rw [normalClosure_le_iff]
  intro f
  exact hft f (by simp)

variable [IsAlgClosed E]

/-- Teorema principal: un primo que divide el grado de la clausura normal de `K⟮x⟯` es `≤ D`. -/
theorem prime_le_of_inTower {D : ℕ} {x : E} (hx : InTower K D x) {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ finrank K (normalClosure K K⟮x⟯ E)) : p ≤ D := by
  obtain ⟨s, hs, hxs⟩ := hx
  obtain ⟨t, ht, hle⟩ := exists_tower_normalClosure_le hs hxs
  exact prime_le_of_dvd_finrank_tower ht hp
    (hdvd.trans (IntermediateField.finrank_dvd_of_le_right hle))

/-- Obstrucción por grado: un primo `p > D` que divide `[K(x) : K]` impide `x ∈ InTower K D`. -/
theorem not_inTower_of_prime_dvd_degree {D : ℕ} {x : E} {p : ℕ} (hp : p.Prime) (hD : D < p)
    (hdeg : p ∣ finrank K K⟮x⟯) : ¬ InTower K D x := by
  intro hx
  have := prime_le_of_inTower hx hp
    (hdeg.trans (IntermediateField.finrank_dvd_of_le_right
      (IntermediateField.le_normalClosure (F := K) (L := E) K⟮x⟯)))
  omega

/-- Obstrucción por Galois: si `[normalClosure : K] = n!` y hay un primo `D < p ≤ n`, `x` no es
alcanzable. -/
theorem not_inTower_of_factorial {D n : ℕ} {x : E} {p : ℕ}
    (hn : finrank K (normalClosure K K⟮x⟯ E) = n.factorial) (hp : p.Prime) (hD : D < p)
    (hpn : p ≤ n) : ¬ InTower K D x := by
  intro hx
  have := prime_le_of_inTower hx hp (hn ▸ Nat.dvd_factorial hp.pos hpn)
  omega

/-- Cota de Alperin–Lang: cada axioma de 2 pliegues (2FA) tiene a lo sumo 21 soluciones
("One-, Two-, and Multi-Fold Origami Axioms", cálculo con bases de Gröbner en Magma). Por
tanto cada paso de 2 pliegues con parámetros construidos genera una extensión de grado `≤ 21`
(y los de 1 pliegue, de grado `≤ 3`), de modo que todo número construible con origami de
2 pliegues sobre `K` está en `InTower K 21`. Esto es un modelado, no un teorema. -/
def twoFoldStepBound : ℕ := 21

/-- Caso 7: si `[K(x) : K] = 215 = 5·43`, el primo `43 > 21` obstruye `x`. La hipótesis procede
del cálculo exacto de `scripts/case7_dedekind.py` (eliminante genuino irreducible de grado 215). -/
theorem case7_obstructed {x : E} (h : finrank K K⟮x⟯ = 215) :
    ¬ InTower K twoFoldStepBound x :=
  not_inTower_of_prime_dvd_degree (p := 43) (by decide) (by unfold twoFoldStepBound; norm_num)
    (by rw [h]; norm_num)

/-- Caso 7, versión de Galois: si la clausura normal tiene grado `215!` (Gal = S₂₁₅,
certificados de Dedekind en `scripts/case7_dedekind.py`), `x` no está en una torre de pasos `≤ 21`. -/
theorem case7_galois_obstructed {x : E}
    (h : finrank K (normalClosure K K⟮x⟯ E) = (215).factorial) :
    ¬ InTower K twoFoldStepBound x :=
  not_inTower_of_factorial (p := 23) h (by decide) (by unfold twoFoldStepBound; norm_num)
    (by norm_num)

/-- AL6ab5a7b, corte `s = 0`: si el grupo de Galois es `S₁₃₂`, es decir
`[normalClosure : K] = 132!` (hipótesis procedente de certificados de Dedekind en `scripts/`),
el primo `23 ≤ 132` con `23 > 21` obstruye `x`. -/
theorem al6ab5a7b_s0_obstructed {x : E}
    (h : finrank K (normalClosure K K⟮x⟯ E) = (132).factorial) :
    ¬ InTower K twoFoldStepBound x :=
  not_inTower_of_factorial (p := 23) h (by decide) (by unfold twoFoldStepBound; norm_num)
    (by norm_num)

/-- **Cota superior para el Open Problem 4.1.** Si la clausura normal de `K(x)/K` tiene grado `n!`
(caso de una raíz de la ecuación general de grado `n`, cuyo grupo de Galois es `Sₙ`) y `n ≥ 23`,
entonces `x` no es construible con origami de 2 pliegues (modelado como `InTower K 21`): el primo
23 divide `n!` y excede la cota de 21 soluciones por axioma de 2 pliegues (Alperin–Lang). Por tanto
el mayor grado `n` resoluble en general por origami de 2 pliegues cumple `n ≤ 22`. -/
theorem twoFold_general_degree_bound {x : E} {n : ℕ} (hn23 : 23 ≤ n)
    (h : finrank K (normalClosure K K⟮x⟯ E) = n.factorial) :
    ¬ InTower K twoFoldStepBound x :=
  not_inTower_of_factorial (p := 23) h (by decide) (by unfold twoFoldStepBound; norm_num) hn23

/-- Si todo paso tiene grado `≤ D` y `p` es un primo con `D < p ≤ n`, la raíz de la ecuación general de
grado `n` no es construible. Con `D = 15` (máximo tabulado por Alperin–Lang), `p = 17` daría `n ≤ 16`. -/
theorem general_degree_bound_of_step_bound {D n p : ℕ} {x : E} (hp : p.Prime) (hD : D < p)
    (hpn : p ≤ n)
    (h : finrank K (normalClosure K K⟮x⟯ E) = n.factorial) : ¬ InTower K D x :=
  not_inTower_of_factorial h hp hD hpn

/-- Cota de paso obtenida por el censo de este proyecto (`scripts/census/`, datos
`scripts/data/census_2fa.json`): de 558 combinaciones de alineamientos (un superconjunto de los
489 axiomas de Alperin–Lang), ninguna tiene más de 15 soluciones genuinas (máximo: AL6ab7ab,
confirmado exactamente); las combinaciones "separables" se descomponen en dos pasos con 2
ecuaciones de grado ≤ 4 en 2 incógnitas (≤ 16 por Bézout) y los pasos de 1 pliegue tienen grado
≤ 3. Modelado, no teorema: todo paso de origami de 2 pliegues tiene grado ≤ 16. -/
def twoFoldStepBoundCensus : ℕ := 16

/-- **Cota superior afinada para el Open Problem 4.1.** Con la cota de paso del censo, el origami de
2 pliegues no resuelve la ecuación general de grado `n ≥ 17` (el primo 17 divide `n!` y excede 16):
el mayor grado resoluble en general cumple `7 ≤ n ≤ 16`. -/
theorem twoFold_general_degree_bound_census {x : E} {n : ℕ} (hn17 : 17 ≤ n)
    (h : finrank K (normalClosure K K⟮x⟯ E) = n.factorial) :
    ¬ InTower K twoFoldStepBoundCensus x :=
  general_degree_bound_of_step_bound (p := 17) (by decide)
    (by unfold twoFoldStepBoundCensus; norm_num) hn17 h

end Origametry41.TowerObstruction

end

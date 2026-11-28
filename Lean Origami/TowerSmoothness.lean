module

public import Mathlib.Data.Nat.Prime.Basic

/-!
# Obstrucción por Suavidad de Torres (Tower-Law Smoothness Obstruction)
Si una torre de extensiones tiene grados de paso d₁, ..., dₘ ∈ [1, D_max],
entonces ningún primo p > D_max puede dividir al grado total ∏ dᵢ, ni por tanto
al grado N de ninguna subextensión contenida en la torre.
-/

@[expose] public section

namespace Origametry41.TowerSmoothness

/-- Ningún primo p > D_max divide a un producto de enteros positivos ≤ D_max. -/
theorem prime_not_dvd_tower_prod {p Dmax : ℕ} (hp : Nat.Prime p) (hgt : Dmax < p) :
    ∀ ds : List ℕ, (∀ d ∈ ds, 1 ≤ d ∧ d ≤ Dmax) → ¬ (p ∣ ds.prod)
  | [], _ => by
      simp only [List.prod_nil]
      exact hp.not_dvd_one
  | d :: tl, hds => by
      simp only [List.prod_cons]
      intro hdvd
      have hd : 1 ≤ d ∧ d ≤ Dmax := hds d (by simp)
      have htl : ∀ x ∈ tl, 1 ≤ x ∧ x ≤ Dmax := fun x hx => hds x (by simp [hx])
      rcases hp.dvd_mul.mp hdvd with hpd | hptl
      · have hle : p ≤ d := Nat.le_of_dvd (by omega) hpd
        omega
      · exact prime_not_dvd_tower_prod hp hgt tl htl hptl

/-- Corolario de inversión: si N tiene un factor primo p > D_max, ninguna torre
    de pasos de grado ≤ D_max puede tener grado total múltiplo de N. -/
theorem degree_obstructed_by_prime {N p Dmax : ℕ}
    (hp : Nat.Prime p) (hpN : p ∣ N) (hgt : Dmax < p)
    (ds : List ℕ) (hds : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ Dmax) :
    ¬ (N ∣ ds.prod) := by
  intro hN
  exact prime_not_dvd_tower_prod hp hgt ds hds (dvd_trans hpN hN)

/-- Aplicación al Caso 7 de AL6ab7aa: el grado exacto de la fibra inversa de Bring–Jerrard es
    N_inv = 215 = 5 · 43 (cálculo exacto en `scripts/case7_dedekind.py`: eliminante genuino
    irreducible sobre ℚ, Gal = S₂₁₅; el valor 138 de la monodromía numérica era incorrecto), y queda
    obstruido para cualquier torre de pasos de grado ≤ 22. La cota 22 cubre el máximo de 21
    soluciones por axioma de 2 pliegues (Alperin–Lang; ver
    `Origametry41.TowerObstruction.twoFoldStepBound`). El teorema es aritmético. -/
theorem case7_inv_215_obstructed (ds : List ℕ) (hds : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ 22) :
    ¬ (215 ∣ ds.prod) := by
  have hp43 : Nat.Prime 43 := by decide
  have h43 : 43 ∣ 215 := by decide
  exact degree_obstructed_by_prime hp43 h43 (by omega) ds hds

end Origametry41.TowerSmoothness

end

import AFTD.Prelude

/-!
# water_filling_reserved_start_bound

Topic: approximation   Node: 850ad84623d1

Provenance: helper lemma. Intermediate lemma for OP-2336 and the water-filling relaxation of arXiv:2611.30731, Sections 2–3.

A greedy job in a pool with fewer marked jobs than machines sees a machine with no preceding marked job. Its start is at most the total unmarked work divided by the number of machines guaranteed to remain unmarked.
-/

open Finset
open scoped BigOperators Pointwise
private theorem water_filling_reserved_start_bound_pool_strip {n m : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j)
    (M : Fin n → Fin m) (P : Finset (Fin n)) (R : Finset (Fin m))
    (k : Fin n) :
    (∑ i ∈ R, ∑ j ∈ P with j < k ∧ M j = i, p j) =
      ∑ j ∈ P with j < k ∧ M j ∈ R, p j := by
  simp only [sum_filter, sum_comm (s := R) (t := P)]
  apply sum_congr rfl
  intro j hj
  by_cases he : j < k <;> simp [he, eq_comm]

theorem water_filling_reserved_start_bound {m n : ℕ}
    (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (M : Fin n → Fin m)
    (P G : Finset (Fin n)) (R : Finset (Fin m))
    (hk : G.card < R.card) (k : Fin n)
    (hmin : ∀ i ∈ R, (∑ j ∈ P with j < k ∧ M j = M k, p j)
                    ≤ ∑ j ∈ P with j < k ∧ M j = i, p j) :
    (∑ j ∈ P with j < k ∧ M j = M k, p j) ≤
       (∑ j ∈ P \ G, p j)/((R.card:ℝ)-G.card) := by
  classical
  let U := R \ G.image M
  let s := ∑ j ∈ P with j < k ∧ M j = M k, p j
  have hs : 0 ≤ s := sum_nonneg (fun j _ => hp j)
  have hcard : R.card ≤ U.card+G.card := by
    calc
      _ ≤ U.card + (G.image M).card := by
        dsimp [U]
        have h := card_le_card (show R ⊆ (R \ G.image M) ∪ G.image M by
          intro i hi; by_cases he : i ∈ G.image M <;> simp [hi,he])
        exact h.trans (card_union_le _ _)
      _ ≤ _ := Nat.add_le_add_left card_image_le _
  have hweak : (R.card : ℝ) - G.card ≤ U.card := by
    have hcast : (R.card:ℝ) ≤ (U.card:ℝ)+G.card := by exact_mod_cast hcard
    linarith
  have hsum : (U.card : ℝ)*s ≤ ∑ i ∈ U, ∑ j ∈ P with j < k ∧ M j = i, p j := by
    simpa using sum_le_sum (s := U) (f := fun _ => s) (fun i hi => hmin i (mem_sdiff.mp hi).1)
  rw [water_filling_reserved_start_bound_pool_strip p hp M P U k] at hsum
  have hsub : P.filter (fun j => j < k ∧ M j ∈ U) ⊆ P \ G := by
    intro j hj
    obtain ⟨hP,_,hM⟩ := mem_filter.mp hj
    exact mem_sdiff.mpr ⟨hP, fun hg => (mem_sdiff.mp hM).2 (mem_image_of_mem _ hg)⟩
  change s ≤ _
  have hden : 0 < (R.card:ℝ)-G.card := sub_pos.mpr (by exact_mod_cast hk)
  rw [le_div_iff₀ hden]
  calc
    s*((R.card:ℝ)-G.card) ≤ U.card*s := by nlinarith [mul_le_mul_of_nonneg_right hweak hs]
    _ ≤ _ := hsum.trans (sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hp j))

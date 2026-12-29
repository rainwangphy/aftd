import AFTD.Prelude

/-!
# multiallocation_full_demand_of_lt

Topic: fair_division   Node: 61143c895cdf

Provenance: helper lemma. Helper for the demand-only lower bound for OP-4269, arXiv:2612.35816 §2 and Theorem 3.

For real additive weights w and prices p on any m items, if p j < w j for every item j, each proper subset has strictly smaller total weight minus price than the full set.
-/

open Finset in
theorem multiallocation_full_demand_of_lt {m : ℕ}
    (w p : Fin m → ℝ) (h : ∀ j, p j < w j) (S : Finset (Fin m)) (hs : S ≠ univ) :
    (∑ j ∈ S, w j) - (∑ j ∈ S, p j) < (∑ j, w j) - (∑ j, p j) := by
  obtain ⟨j,hj⟩ : ∃ j, j ∉ S := by
    by_contra! h
    exact hs (eq_univ_of_forall h)
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  have hp : 0 < ∑ i ∈ univ \ S, (w i - p i) :=
    sum_pos (fun i _ => sub_pos.mpr (h i)) ⟨j,mem_sdiff.mpr ⟨mem_univ _,hj⟩⟩
  have eq := sum_sdiff (subset_univ S) (f := fun i => w i - p i)
  linarith

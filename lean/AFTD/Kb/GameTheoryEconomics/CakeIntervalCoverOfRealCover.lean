import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeRealWeightIntervalCover
import AFTD.Kb.GameTheoryEconomics.CakeIntervalCover

/-!
# cake_interval_cover_of_real_cover

Topic: fair_division   Node: a1a1f2da5264

Provenance: helper lemma. step towards cake_common_query_curve

Let 1 ≤ m, let who, lo, hi describe interval queries with integer cell weights w, and let d : Fin m → ℤ with |d l| ≤ 1. If d is covered by a real z and real coefficients a whose w-weighted cost is at most u, then the integer-cover predicate cake_interval_cover who lo hi w i r d u holds: there are integers z and a g with |z|, |a g| ≤ m, the same pointwise domination and the same weighted bound.
-/

open Finset

/-- Integer-weight special case of the total-unimodularity integralization, yielding cake_interval_cover. -/
theorem cake_interval_cover_of_real_cover {n m t : ℕ} (hm : 1 ≤ m)
    (who : Fin t → Fin n) (lo hi : Fin t → ℕ) (w : Fin m → ℕ)
    (i : Fin n) (r : ℕ) (d : Fin m → ℤ) (u : ℝ)
    (hd : ∀ l : Fin m, |d l| ≤ (1 : ℤ))
    (h : ∃ z : ℝ, ∃ a : Fin t → ℝ,
      (∀ l : Fin m, (d l : ℝ) ≤ z + ∑ g : Fin t,
        if (g : ℕ) < r ∧ who g = i ∧ lo g ≤ l.val ∧ l.val < hi g then a g else 0) ∧
      (∑ l : Fin m, (w l : ℝ) * (z + ∑ g : Fin t,
        if (g : ℕ) < r ∧ who g = i ∧ lo g ≤ l.val ∧ l.val < hi g then a g else 0)) ≤ u) :
    cake_interval_cover who lo hi w i r d u := by
  obtain ⟨z,a,hz,ha,hc,hu⟩ := cake_real_weight_interval_cover hm who lo hi
    (fun l => (w l : ℝ)) (fun l => Nat.cast_nonneg _) i r d u hd h
  refine ⟨z,a,hz,ha,hc,?_⟩
  push_cast
  exact hu

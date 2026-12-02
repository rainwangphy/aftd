import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalDistance

/-!
# total_distance_nonneg

Topic: social_choice   Node: 5a6cb6ebe221

Provenance: helper lemma. Cai, Gao, Ramakrishnan, Wang, Distortion of Metric Voting with Bounded Randomness, arXiv:2602.08871, Section 2.2

The total distance from any candidate to all voters in a pseudometric space is nonnegative.
-/

/-- The total distance from any candidate to all voters is nonnegative. -/
lemma total_distance_nonneg {V C M : Type*} [Fintype V] [PseudoMetricSpace M]
    (fV : V → M) (fC : C → M) (c : C) :
    0 ≤ total_distance fV fC c := by
  rw [total_distance]
  exact Finset.sum_nonneg (fun v _ => dist_nonneg)

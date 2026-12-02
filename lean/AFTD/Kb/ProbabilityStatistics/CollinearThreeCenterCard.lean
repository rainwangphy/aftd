import AFTD.Prelude
import AFTD.Kb.ProbabilityStatistics.CollinearThreeCenter

/-!
# collinear_three_center_card

Topic: estimation   Node: 880cd934f99d

Provenance: helper lemma. folklore

For any strictly positive real number $a_0 > 0$, the collinear three-center codebook $L = \text{collinear\_three\_center}(a_0) = \{(-a_0, 0), (0, 0), (a_0, 0)\}$ has cardinality 3.
-/

/-- The collinear three-center codebook has cardinality 3 when a0 is strictly positive. -/
theorem collinear_three_center_card (a0 : ℝ) (ha0 : 0 < a0) :
    (collinear_three_center a0).card = 3 := by
  have h1 : (-a0, (0 : ℝ)) ≠ (0, 0) := by
    intro h
    have : -a0 = 0 := congr_arg Prod.fst h
    linarith
  have h2 : (-a0, (0 : ℝ)) ≠ (a0, 0) := by
    intro h
    have : -a0 = a0 := congr_arg Prod.fst h
    linarith
  have h3 : ((0 : ℝ), (0 : ℝ)) ≠ (a0, 0) := by
    intro h
    have : (0 : ℝ) = a0 := congr_arg Prod.fst h
    linarith
  unfold collinear_three_center
  rw [Finset.card_insert_of_notMem]
  · rw [Finset.card_pair h3]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h1, h2⟩

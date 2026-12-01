import AFTD.Prelude
import AFTD.Kb.Tcs.BoundingBox
import AFTD.Kb.Tcs.GuillotineTree
import AFTD.Kb.Tcs.GuillotineTreeRectangles
import AFTD.Kb.Tcs.GuillotineMinGuards

/-!
# GuillotineRVGPolyTimeAlgorithm

Topic: algorithms   Node: 796f7cbf6abe

Provenance: formalization of a published result. Source: arXiv:2611.36704 Sec. 4.2, Complete Rectangulations are no Easier to Guard

A polynomial-time algorithm for the rectangulation vertex guarding problem on guillotine trees consists of an evaluation function eval mapping a bounding box b : BoundingBox ℚ, a guillotine tree t : GuillotineTree ℚ, and a bound k : ℕ to a pair of a boolean answer and a step count in ℕ, a polynomial step bound step_bound asserting that there exists C : ℕ such that for all b, t, and k, (eval b t k).2 ≤ ((guillotine_tree_rectangles b t).length + 1) ^ C, and a proof sound that (eval b t k).1 = true if and only if guillotine_min_guards b t ≤ k.
-/

/-- A polynomial-time algorithm for RVG on guillotine rectangulations. -/
structure GuillotineRVGPolyTimeAlgorithm where
  eval : BoundingBox ℚ → GuillotineTree ℚ → ℕ → Bool × ℕ
  step_bound : ∃ C : ℕ, ∀ (b : BoundingBox ℚ) (t : GuillotineTree ℚ) (k : ℕ),
    (eval b t k).2 ≤ ((guillotine_tree_rectangles b t).length + 1) ^ C
  sound : ∀ (b : BoundingBox ℚ) (t : GuillotineTree ℚ) (k : ℕ),
    (eval b t k).1 = true ↔ guillotine_min_guards b t ≤ k

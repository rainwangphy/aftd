import AFTD.Prelude
import AFTD.Kb.Tcs.IsSkewStarter
import AFTD.Kb.Tcs.UniquelyK4SaturatedMaxDegreeSixOrderTwelve

/-!
# skew_starter_exists_seven

Topic: combinatorics   Node: e4014c67f1ae

Provenance: helper lemma. arXiv:2612.48446 Section 1

There exists a skew starter in the cyclic group of integers modulo 7.
-/

/-- Existence of a skew starter in the cyclic group of order 7. -/
theorem skew_starter_exists_seven :
    ∃ S : Finset (Sym2 (ZMod 7)), is_skew_starter 7 S := by
  open Sym2 in
  use {s(1, 3), s(2, 6), s(4, 5)}
  dsimp [is_skew_starter]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

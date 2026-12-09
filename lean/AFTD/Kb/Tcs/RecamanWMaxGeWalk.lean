import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanWMax
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps

/-!
# recaman_w_max_ge_walk

Topic: combinatorics   Node: e3640979fafc

Provenance: helper lemma. scout/2612-03291-recam-an-s-sequence-at-high-altitude.md

For every integer walk u of length N starting at zero with unit steps, the number of witnessed up-steps in u is at most W_max(N).
-/

/-- Any length-N unit-step walk from zero has at most W_max(N) witnessed up-steps. -/
theorem recaman_w_max_ge_walk (N : ℕ) (u : Fin (N + 1) → ℤ)
    (h0 : u 0 = 0) (hu : finite_walk N u) :
    (finite_walk_witnessed_up_steps u).card ≤ recaman_w_max N := by
  change (finite_walk_witnessed_up_steps u).card ≤
    sSup { (finite_walk_witnessed_up_steps v).card | (v : Fin (N + 1) → ℤ) (_ : v 0 = 0) (_ : finite_walk N v) }
  apply le_csSup
  · use N
    rintro x ⟨v, -, -, rfl⟩
    have : (finite_walk_witnessed_up_steps v).card ≤ Fintype.card (Fin N) := Finset.card_le_univ _
    simpa using this
  · exact ⟨u, h0, hu, rfl⟩

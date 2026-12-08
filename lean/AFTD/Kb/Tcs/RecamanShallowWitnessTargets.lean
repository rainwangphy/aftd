import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps

/-!
# recaman_shallow_witness_targets

Topic: combinatorics   Node: 90ac396af51b

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§5 and 7. The cumulative height label is from the source.

The witnessed rises whose latest witness window has no chronological decrease of three height units.
-/

noncomputable def recaman_shallow_witness_targets {N : ℕ} (u : Fin (N+1) → ℤ) : Finset (Fin N) := by
  classical
  exact (finite_walk_witnessed_up_steps u).filter (fun t => ∃ s, finite_walk_witness u s t ∧
    (∀ z, finite_walk_witness u z t → z ≤ s) ∧
    ∀ i j, s ≤ i → i ≤ j → j ≤ t.castSucc → u i ≤ u j + 2)

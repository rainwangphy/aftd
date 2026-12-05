import AFTD.Prelude
import AFTD.Kb.Tcs.RootInsertionCorrectedDrawn
import AFTD.Kb.Tcs.RootInsertionCorrectedObserved

/-!
# RootInsertionCorrected.rooted

Topic: combinatorics   Node: ee634cebff39

Provenance: helper lemma. step towards finite_rooted_two_time_corrected_insertion

The number of permutations of Fin(n+1) whose drawn-set at time j has observed value u and at time k has observed value w.
-/

/-- Two-time histogram over permutations with a distinguished root. -/
noncomputable def RootInsertionCorrected.rooted (n : ℕ) (g : Finset (Fin n) → ℕ) (j k u w : ℕ) : ℕ := by classical exact ((Finset.univ : Finset (Equiv.Perm (Fin (n+1)))).filter (fun p => RootInsertionCorrected.observed g (RootInsertionCorrected.drawn n p j) = u ∧ RootInsertionCorrected.observed g (RootInsertionCorrected.drawn n p k) = w)).card

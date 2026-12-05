import AFTD.Prelude

/-!
# RootInsertionCorrected.drawn

Topic: combinatorics   Node: 3a29998bad84

Provenance: helper lemma. step towards finite_rooted_two_time_corrected_insertion

The set of non-root labels appearing in positions 0..j of a permutation of Fin(n+1).
-/

/-- Prefix drawn-set of a permutation at time j. -/
noncomputable def RootInsertionCorrected.drawn (n : ℕ) (p : Equiv.Perm (Fin (n+1))) (j : ℕ) : Finset (Fin n) := by classical exact Finset.univ.filter (fun v => ∃ i : Fin (n + 1), i.val ≤ j ∧ p i = Fin.castSucc v)

import AFTD.Prelude
import AFTD.Kb.Tcs.CommonSubsequences

/-!
# common_subsequences_card_le_one_of_length_eq

Topic: information   Node: d48c67bf7251

Provenance: helper lemma. arXiv:2612.50645, Lemma 1 proof

If a list u has length L, then for any list v, the cardinality of the finite set common_subsequences L u v is at most 1.
-/

/-- If u has length L, there is at most one common subsequence of length L with any list v. -/
theorem common_subsequences_card_le_one_of_length_eq {α : Type*} [DecidableEq α] (L : ℕ) (u v : List α) (hu : u.length = L) : (common_subsequences L u v).card ≤ 1 := by
  unfold common_subsequences
  subst hu
  rw [List.sublistsLen_length]
  refine le_trans (Finset.card_le_card Finset.inter_subset_left) ?_
  simp

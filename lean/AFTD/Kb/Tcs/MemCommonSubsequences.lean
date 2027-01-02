import AFTD.Prelude
import AFTD.Kb.Tcs.CommonSubsequences

/-!
# mem_common_subsequences

Topic: information   Node: 6ecadae85197

Provenance: helper lemma. arXiv:2612.50645, Section II-A

A list w belongs to the finite set common_subsequences L u v if and only if w is a sublist of u, w is a sublist of v, and the length of w is L.
-/

/-- Characterization of membership in the set of common subsequences of length L. -/
theorem mem_common_subsequences {α : Type*} [DecidableEq α] (L : ℕ) (u v w : List α) : w ∈ common_subsequences L u v ↔ w.Sublist u ∧ w.Sublist v ∧ w.length = L := by
  simp [common_subsequences, List.mem_sublistsLen]
  tauto

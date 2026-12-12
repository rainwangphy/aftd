import AFTD.Prelude
import AFTD.Kb.Tcs.Distinguishes

/-!
# not_distinguishes_empty_of_ne

Topic: combinatorics   Node: c8c71d553c61

Provenance: helper lemma. arXiv:2612.16887 (A Short Combinatorial Proof of the Eventown Theorem), Section 2

If a family F of finite sets contains two distinct members A, B ∈ F with A ≠ B, then the empty set does not distinguish F.
-/

/-- The empty set does not distinguish a family containing two distinct sets. -/
theorem not_distinguishes_empty_of_ne {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (A B : Finset α) (hA : A ∈ F) (hB : B ∈ F) (hne : A ≠ B) :
    ¬ Distinguishes F ∅ := by
  intro h
  have h_inter : A ∩ ∅ = B ∩ ∅ := by simp
  exact hne (h A hA B hB h_inter)

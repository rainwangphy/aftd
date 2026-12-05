import AFTD.Prelude

/-!
# RootInsertionCorrected.factor

Topic: combinatorics   Node: 3bcf2985a49f

Provenance: helper lemma. step towards finite_rooted_two_time_corrected_insertion

Product of factorials r! (s-r)! (n-s)! attached to inserting the root at the three bands.
-/

/-- The factorial weight factor n r s. -/
def RootInsertionCorrected.factor (n r s : ℕ) : ℕ := r.factorial * (s-r).factorial * (n-s).factorial

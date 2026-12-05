import AFTD.Prelude
import AFTD.Kb.Tcs.RootInsertionCorrectedObserved

/-!
# RootInsertionCorrected.nested

Topic: combinatorics   Node: e7779defb950

Provenance: helper lemma. step towards finite_rooted_two_time_corrected_insertion

Sum over T of size s with observed value w of the number of subsets S of T of size r with observed value u.
-/

/-- Nested subset histogram. -/
noncomputable def RootInsertionCorrected.nested (n : ℕ) (g : Finset (Fin n) → ℕ) (r s u w : ℕ) : ℕ := by classical exact ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset, if T.card = s ∧ RootInsertionCorrected.observed g T = w then ((T.powerset).filter (fun S => S.card = r ∧ RootInsertionCorrected.observed g S = u)).card else 0

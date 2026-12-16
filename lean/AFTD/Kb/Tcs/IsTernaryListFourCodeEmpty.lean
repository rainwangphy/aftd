import AFTD.Prelude
import AFTD.Kb.Tcs.IsTernaryListFourCode

/-!
# is_ternary_list_four_code_empty

Topic: information   Node: 6251016ba27c

Provenance: helper lemma. folklore

For every natural number $n$, the empty code of length $n$ is a ternary list-4 code.
-/

/-- The empty ternary code is list-4. -/
theorem is_ternary_list_four_code_empty (n : ℕ) :
    IsTernaryListFourCode (∅ : Finset (Fin n → Fin 3)) := by
  intro B hB
  simp

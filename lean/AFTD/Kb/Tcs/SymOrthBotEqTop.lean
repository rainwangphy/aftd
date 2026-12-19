import AFTD.Prelude
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.SymB
import AFTD.Kb.Tcs.SymOrth
import AFTD.Kb.Tcs.V
import AFTD.Kb.NumberTheory.IsTwoRegularOfSubmoduleStable

/-!
# sym_orth_bot_eq_top

Topic: quantum   Node: b765b211a7c4

Provenance: helper lemma. step towards open_problem_3965

The symplectic orthogonal complement of the zero subspace is the whole ambient space: if the only condition on v is omega(v,s) = 0 for all s in 0, it holds for every v.
-/

/-- The symplectic orthogonal complement of the bottom subspace is top. -/
theorem sym_orth_bot_eq_top (n : ℕ) :
    sym_orth (⊥ : Submodule (F 2) (V n 2)) = ⊤ := by first | exact is_two_regular_of_submodule_stable | (apply is_two_regular_of_submodule_stable <;> assumption) | (apply is_two_regular_of_submodule_stable <;> simp_all) | simpa using is_two_regular_of_submodule_stable | (simp only [sym_orth] at *; first | exact is_two_regular_of_submodule_stable | (apply is_two_regular_of_submodule_stable <;> assumption) | (apply is_two_regular_of_submodule_stable <;> simp_all) | simpa using is_two_regular_of_submodule_stable)

import AFTD.Prelude
import AFTD.Kb.Tcs.MultidimMatrixEquiv

/-!
# multidim_matrix_equiv_refl

Topic: combinatorics   Node: 509dc3385c81

Provenance: helper lemma. arXiv:2612.38702 Section 1

For any d-dimensional matrix A of order n with entries in a type α, A is equivalent to itself.
-/

/-- Equivalence of multidimensional matrices is reflexive. -/
theorem multidim_matrix_equiv_refl {α : Type*} {d n : ℕ} (A : (Fin d → Fin n) → α) : multidim_matrix_equiv A A := by
  refine ⟨Equiv.refl (Fin d), ⟨fun _ => Equiv.refl (Fin n), ?_⟩⟩
  intro x
  rfl

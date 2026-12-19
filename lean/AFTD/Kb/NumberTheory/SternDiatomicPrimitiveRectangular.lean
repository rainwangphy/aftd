import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges

/-!
# stern_diatomic_primitive_rectangular

Topic: elementary_number_theory   Node: 58d81c0fdee9

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Intermediate reduction for the dyadic shift criterion.

For every natural m, there is an integer vector of length m+1 having an odd coordinate whose first m shifted half-filter moments at shifts 1 through m all vanish.
-/

theorem stern_diatomic_primitive_rectangular (m : ℕ) :
    ∃ f : Fin (m+1) → ℤ, DiatomicLift.primitive f ∧ DiatomicSecond.null m f := by
  let M : Matrix (Fin (m+1)) (Fin (m+1)) ℤ :=
    fun i j => if i.val < m then DiatomicLift.t (j.val + (i.val + 1)) else 0
  have hdet : M.det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero (Fin.last m)
    intro j
    dsimp [M]
    split_ifs with h
    · exfalso; revert h; simp
    · rfl
  rcases DiatomicLift.primitive_kernel hdet with ⟨f, hprim, hker⟩
  use f
  refine ⟨hprim, ?_⟩
  intro i hi
  have heq : DiatomicSecond.ev DiatomicLift.t f (i + 1) = M.mulVec f ⟨i, by omega⟩ := by
    dsimp [DiatomicSecond.ev, M, Matrix.mulVec]
    have h : (⟨i, by omega⟩ : Fin (m+1)).val < m := hi
    simp only [h, ↓reduceIte]
    rfl
  rw [heq, hker]
  rfl

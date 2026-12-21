import AFTD.Prelude
import AFTD.Kb.Physics.CyclicAnticoherentMatrix

/-!
# cyclic_anticoherent_spin_basis_t_one_two

Topic: quantum_mechanics   Node: 77530536b9b6

Provenance: formalization of a published result. Source: OP-4070

For t = 1 and N = 2, there exist unit complex numbers z : Fin 3 → ℂ satisfying z (Fin.rev k) = z k for all k, such that (2 : ℂ) • (cyclic_anticoherent_matrix 1 2 z * (cyclic_anticoherent_matrix 1 2 z).conjTranspose) = 1.
-/

/-- Base case t = 1, N = 2 of OP-4070 admits a cyclic anticoherent spin basis. -/
theorem cyclic_anticoherent_spin_basis_t_one_two :
    ∃ z : Fin 3 → ℂ, (∀ k, ‖z k‖ = 1) ∧ (∀ k, z (Fin.rev k) = z k) ∧
      (2 : ℂ) • (cyclic_anticoherent_matrix 1 2 z * (cyclic_anticoherent_matrix 1 2 z).conjTranspose) = 1 := by
  let z : Fin 3 → ℂ := ![1, Complex.I, 1]
  refine ⟨z, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> simp [z]
  · intro k
    fin_cases k <;> simp [z, Fin.rev]
  · have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have h3 : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have h2' : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by rw [sq, h2]
    have h3' : ((Real.sqrt 3 : ℝ) : ℂ)^2 = 3 := by rw [sq, h3]
    have h3inv : ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ ^ 2 = (3 : ℂ)⁻¹ := by
      rw [inv_pow, h3']
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
    have hs3 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)).ne'
    ext i j
    fin_cases i <;> fin_cases j <;>
    simp [cyclic_anticoherent_matrix, z, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    field_simp [hs2, hs3]
    all_goals ring_nf
    all_goals simp only [h2', h3inv, Complex.I_sq]
    all_goals norm_num

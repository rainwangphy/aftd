import AFTD.Prelude

/-!
# schur_choi_state_diagonal_unitary_equality

Topic: quantum   Node: eab3d1c97b94

Provenance: helper lemma. arXiv:2003.14405, Proposition 12

For any positive natural number n with [NeZero n] and any vector u : Fin n → ℂ, the normalized Choi matrix ρ_C with entries (1/n) * (Matrix.vecMulVec u (star u)) p.1 q.1 when p.1 = p.2 and q.1 = q.2 and 0 elsewhere equals Matrix.vecMulVec v (star v), where v q = (1/√n) * (Matrix.diagonal u) q.2 q.1.
-/

open scoped ComplexOrder BigOperators in
/-- Choi state of a rank-one toroidal outer product equals the Choi state of the corresponding diagonal matrix. -/
theorem schur_choi_state_diagonal_unitary_equality (n : ℕ) [NeZero n] (u : Fin n → ℂ) :
    let ρ_C : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
      Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then
        (1 / (n : ℂ)) * (Matrix.vecMulVec u (star u)) p.1 q.1 else 0
    let U : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal u
    let v : Fin n × Fin n → ℂ := fun q => (1 / (Real.sqrt (n : ℝ) : ℂ)) * U q.2 q.1
    ρ_C = Matrix.vecMulVec v (star v) := by
  intro ρ_C U v
  ext p q
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  simp only [ρ_C, U, v, Matrix.of_apply, Matrix.vecMulVec_apply, Matrix.diagonal_apply, Pi.star_apply]
  by_cases hp : p1 = p2
  · subst p2
    by_cases hq : q1 = q2
    · subst q2
      simp only [if_true, and_self]
      have hnpos : (0 : ℝ) < (n : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
      have hsqrtpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos_of_pos hnpos
      have hsqrtne : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsqrtpos.ne'
      have hsq_real : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hnpos)
      have hsq : (Real.sqrt (n : ℝ) : ℂ) ^ 2 = (n : ℂ) := by exact_mod_cast hsq_real
      have hA2 : (1 / (Real.sqrt (n : ℝ) : ℂ)) * (1 / (Real.sqrt (n : ℝ) : ℂ))
          = 1 / (n : ℂ) := by
        rw [show (1 / (Real.sqrt (n : ℝ) : ℂ)) * (1 / (Real.sqrt (n : ℝ) : ℂ))
            = 1 / ((Real.sqrt (n : ℝ) : ℂ) ^ 2) by
              rw [pow_two]
              field_simp [hsqrtne]]
        rw [hsq]
      have hstarA : star (1 / (Real.sqrt (n : ℝ) : ℂ))
          = 1 / (Real.sqrt (n : ℝ) : ℂ) := by simp
      rw [star_mul, hstarA]
      calc
        1 / (n : ℂ) * (u p1 * star (u q1))
            = ((1 / (Real.sqrt (n : ℝ) : ℂ)) *
                (1 / (Real.sqrt (n : ℝ) : ℂ))) * (u p1 * star (u q1)) := by
                rw [hA2]
        _ = 1 / (Real.sqrt (n : ℝ) : ℂ) * u p1 *
              (star (u q1) * (1 / (Real.sqrt (n : ℝ) : ℂ))) := by ring
    · have hq' : q2 ≠ q1 := fun h => hq h.symm
      simp [hq, hq']
  · have hp' : p2 ≠ p1 := fun h => hp h.symm
    by_cases hq : q1 = q2
    · subst q2
      simp [hp, hp']
    · have hq' : q2 ≠ q1 := fun h => hq h.symm
      simp [hp, hp', hq, hq']

import AFTD.Prelude
import AFTD.Kb.Tcs.ToroidalRank
import AFTD.Kb.Tcs.IsToroidal

/-!
# schur_channel_diagonal_simulation_zero_error

Topic: quantum   Node: 306c7ed4155c

Provenance: formalization of a published result. Source: arXiv:2003.14405, Proposition 12

For any positive integer n with [NeZero n] and every toroidal n by n matrix C (is_toroidal C), defining ρ_C as the matrix with entries (1/n) * C p.1 q.1 when p.1 = p.2 and q.1 = q.2 and 0 elsewhere, there exist a tuple of non-negative probabilities p : Fin M → ℝ with ∑ l, p l = 1 where M = toroidal_rank C, and matrices U : Fin M → Matrix (Fin n) (Fin n) ℂ satisfying (U l).conjTranspose * U l = 1, such that ρ_C = ∑ l : Fin M, (p l : ℂ) • Matrix.vecMulVec (v l) (star (v l)), where v l q = (1/√n) * U l q.2 q.1.
-/

lemma schur_channel_diagonal_simulation_zero_error_sqrt_star (n : ℕ) [NeZero n] :
    (1 / (Real.sqrt (n : ℝ) : ℂ)) * star (1 / (Real.sqrt (n : ℝ) : ℂ)) = 1 / (n : ℂ) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hn_pos)
  have hstar : star (1 / (Real.sqrt (n : ℝ) : ℂ)) = 1 / (Real.sqrt (n : ℝ) : ℂ) := by
    change (starRingEnd ℂ) (1 / (Real.sqrt (n : ℝ) : ℂ)) = 1 / (Real.sqrt (n : ℝ) : ℂ)
    rw [map_div₀, map_one]
    congr 1
    exact Complex.conj_ofReal (Real.sqrt (n : ℝ))
  rw [hstar]
  have hmul : (1 / (Real.sqrt (n : ℝ) : ℂ)) * (1 / (Real.sqrt (n : ℝ) : ℂ)) = 1 / ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hmul, hsq]
  push_cast
  rfl

lemma schur_channel_diagonal_simulation_zero_error_entry (n : ℕ) [NeZero n]
    (C : Matrix (Fin n) (Fin n) ℂ) (M : ℕ)
    (p_idx q_idx : Fin n × Fin n)
    (p : Fin M → ℝ) (u : Fin M → Fin n → ℂ)
    (hC : C = ∑ j, (p j : ℂ) • Matrix.vecMulVec (u j) (star (u j))) :
    (if p_idx.1 = p_idx.2 ∧ q_idx.1 = q_idx.2 then (1 / (n : ℂ)) * C p_idx.1 q_idx.1 else 0) =
      ∑ l : Fin M,
        (p l : ℂ) •
          ((1 / (Real.sqrt (n : ℝ) : ℂ) * if p_idx.2 = p_idx.1 then u l p_idx.2 else 0) *
            star (1 / (Real.sqrt (n : ℝ) : ℂ) * if q_idx.2 = q_idx.1 then u l q_idx.2 else 0)) := by
  rcases p_idx with ⟨p1, p2⟩
  rcases q_idx with ⟨q1, q2⟩
  dsimp only
  by_cases hp : p1 = p2
  · subst hp
    by_cases hq : q1 = q2
    · subst hq
      simp only [and_self, ↓reduceIte]
      have hterm : ∀ l : Fin M,
          (p l : ℂ) • ((1 / (Real.sqrt (n : ℝ) : ℂ) * u l p1) * star (1 / (Real.sqrt (n : ℝ) : ℂ) * u l q1)) =
          (1 / (n : ℂ)) * ((p l : ℂ) • (u l p1 * star (u l q1))) := by
        intro l
        rw [star_mul]
        have h1 : star (1 / (Real.sqrt (n : ℝ) : ℂ)) * (1 / (Real.sqrt (n : ℝ) : ℂ)) = 1 / (n : ℂ) := by
          rw [mul_comm, schur_channel_diagonal_simulation_zero_error_sqrt_star]
        simp only [smul_eq_mul]
        calc
          (p l : ℂ) * ((1 / (Real.sqrt (n : ℝ) : ℂ) * u l p1) * (star (u l q1) * star (1 / (Real.sqrt (n : ℝ) : ℂ))))
          _ = (star (1 / (Real.sqrt (n : ℝ) : ℂ)) * (1 / (Real.sqrt (n : ℝ) : ℂ))) * ((p l : ℂ) * (u l p1 * star (u l q1))) := by ring
          _ = (1 / (n : ℂ)) * ((p l : ℂ) * (u l p1 * star (u l q1))) := by rw [h1]
      simp_rw [hterm]
      rw [← Finset.mul_sum]
      congr 1
      conv_lhs => rw [hC]
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    · simp only [hq, and_false, ↓reduceIte]
      have hq' : ¬(q2 = q1) := Ne.symm hq
      simp only [if_neg hq', mul_zero, star_zero, smul_zero]
      exact (Finset.sum_const_zero).symm
  · simp only [hp, false_and, ↓reduceIte]
    have hp' : ¬(p2 = p1) := Ne.symm hp
    simp only [if_neg hp', mul_zero, zero_mul, smul_zero]
    exact (Finset.sum_const_zero).symm

open scoped ComplexOrder BigOperators in
/-- Exact simulation of a toroidal dephasing channel by unitaries with M = toroidal_rank C outcomes gives zero error. -/
theorem schur_channel_diagonal_simulation_zero_error (n : ℕ) [NeZero n]
    (C : Matrix (Fin n) (Fin n) ℂ) (htor : is_toroidal C) :
    let ρ_C : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
      Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then (1 / (n : ℂ)) * C p.1 q.1 else 0
    let M := toroidal_rank C
    ∃ (p : Fin M → ℝ) (_hp_nonneg : ∀ l, 0 ≤ p l) (_hp_sum : ∑ l, p l = 1)
      (U : Fin M → Matrix (Fin n) (Fin n) ℂ) (_hU : ∀ l, (U l).conjTranspose * U l = 1),
      let v : Fin M → Fin n × Fin n → ℂ :=
        fun l q => (1 / (Real.sqrt (n : ℝ) : ℂ)) * U l q.2 q.1
      ρ_C = ∑ l : Fin M, (p l : ℂ) • Matrix.vecMulVec (v l) (star (v l)) := by
  have hmem : toroidal_rank C ∈ {N : ℕ | ∃ (p : Fin N → ℝ) (u : Fin N → Fin n → ℂ),
      (∀ j, 0 < p j) ∧ (∑ j, p j = 1) ∧ (∀ j k, ‖u j k‖ = 1) ∧
      C = ∑ j, (p j : ℂ) • Matrix.vecMulVec (u j) (star (u j))} :=
    Nat.sInf_mem htor
  rcases hmem with ⟨p, u, hp, hsum, hu, hC⟩
  refine ⟨p, fun l => le_of_lt (hp l), hsum, fun l => Matrix.diagonal (u l), ?_, ?_⟩
  · intro l
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    have h1 : (fun i => star (u l i) * u l i) = (fun _ => 1) := by
      funext i
      have hz := hu l i
      rw [Complex.norm_def] at hz
      have hsq : Complex.normSq (u l i) = 1 := Real.sqrt_eq_one.mp hz
      change (starRingEnd ℂ) (u l i) * (u l i) = 1
      rw [← Complex.normSq_eq_conj_mul_self, hsq, Complex.ofReal_one]
    rw [show (fun i => star (u l) i * u l i) = (fun _ => (1 : ℂ)) from h1, Matrix.diagonal_one]
  · ext p_idx q_idx
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.of_apply, Pi.star_apply, Matrix.diagonal_apply]
    exact schur_channel_diagonal_simulation_zero_error_entry n C (toroidal_rank C) p_idx q_idx p u hC

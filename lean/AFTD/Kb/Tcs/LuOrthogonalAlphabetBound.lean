import AFTD.Prelude

/-!
# lu_orthogonal_alphabet_bound

Topic: graphs   Node: b86f2d0a4c95

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Fourier cancellation for the coefficients of the trace of a cyclic transfer. Experiment 65011.

Given a subset A of a finite field and complex rows indexed by A of modulus one that are mutually orthogonal on all columns in the field, applying the matrix to v and restricting to columns in A gives squared Euclidean norm at most q times that of v on A. Enlarge the sum on the left to all columns by nonnegativity. Cast to the complex numbers, expand each squared norm via z*star z, distribute both sums and commute the finite sums. The cross terms vanish by orthogonality and the diagonal terms cost q.
-/

open Finset Complex in
theorem lu_orthogonal_alphabet_bound {F : Type} [Field F] [Fintype F]
    (A : Finset F) (H : F → F → ℂ) (v : F → ℂ)
    (norm : ∀ a ∈ A, ∀ b, ‖H a b‖ = 1)
    (ortho : ∀ a ∈ A, ∀ c ∈ A, a ≠ c →
      ∑ b : F, H a b * star (H c b) = 0) :
    ∑ b ∈ A, ‖∑ a ∈ A, v a * H a b‖ ^ 2 ≤
      (Nat.card F:ℝ) * ∑ a ∈ A, ‖v a‖ ^ 2 := by
  have hmul_conj_star : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    have h := Complex.mul_conj z
    rw [Complex.normSq_eq_norm_sq] at h
    simpa [Complex.star_def] using h
  have hC : ∑ b : F, (∑ a ∈ A, v a * H a b) * star (∑ a ∈ A, v a * H a b)
      = ((Nat.card F : ℝ) * ∑ a ∈ A, ‖v a‖ ^ 2 : ℂ) := by
    have hexpand : ∑ b : F, (∑ a ∈ A, v a * H a b) * star (∑ a ∈ A, v a * H a b)
        = ∑ b : F, ∑ a ∈ A, ∑ c ∈ A, (v a * H a b) * star (v c * H c b) := by
      congr 1 with b
      rw [star_sum, Finset.sum_mul_sum]
    rw [hexpand]
    have hcomm : ∑ b : F, ∑ a ∈ A, ∑ c ∈ A, (v a * H a b) * star (v c * H c b)
        = ∑ a ∈ A, ∑ c ∈ A, ∑ b : F, (v a * H a b) * star (v c * H c b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_comm]
    rw [hcomm]
    have hinner : ∀ a ∈ A, ∑ c ∈ A, ∑ b : F, (v a * H a b) * star (v c * H c b)
        = v a * star (v a) * (Nat.card F : ℂ) := by
      intro a ha
      have hfac : ∀ c, ∑ b : F, (v a * H a b) * star (v c * H c b)
          = (v a * star (v c)) * ∑ b : F, H a b * star (H c b) := by
        intro c
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [star_mul]
        ring
      simp_rw [hfac]
      rw [Finset.sum_eq_single a]
      · have hdiag : ∑ b : F, H a b * star (H a b) = (Nat.card F : ℂ) := by
          have hterm : ∀ b, H a b * star (H a b) = (1 : ℂ) := by
            intro b
            rw [hmul_conj_star, norm a ha b]
            norm_num
          simp_rw [hterm]
          simp [Finset.sum_const, Nat.card_eq_fintype_card]
        rw [hdiag]
      · intro c hc hca
        rw [ortho a ha c hc (Ne.symm hca), mul_zero]
      · intro h
        exact absurd ha h
    rw [Finset.sum_congr rfl hinner]
    have hdiag2 : ∀ a ∈ A, v a * star (v a) * (Nat.card F : ℂ)
        = (Nat.card F : ℂ) * ((‖v a‖ ^ 2 : ℝ) : ℂ) := by
      intro a _
      rw [hmul_conj_star]
      ring
    rw [Finset.sum_congr rfl hdiag2]
    rw [← Finset.mul_sum]
    rw [← Complex.ofReal_sum]
    rw [← Complex.ofReal_natCast]
  have hreal : ∑ b : F, ‖∑ a ∈ A, v a * H a b‖ ^ 2
      = (Nat.card F : ℝ) * ∑ a ∈ A, ‖v a‖ ^ 2 := by
    have hC' := hC
    simp_rw [hmul_conj_star] at hC'
    rw [← Complex.ofReal_sum] at hC'
    rw [← Complex.ofReal_mul] at hC'
    exact Complex.ofReal_inj.mp hC'
  calc ∑ b ∈ A, ‖∑ a ∈ A, v a * H a b‖ ^ 2
      ≤ ∑ b : F, ‖∑ a ∈ A, v a * H a b‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg (s := A) (fun b => by positivity)
    _ = (Nat.card F : ℝ) * ∑ a ∈ A, ‖v a‖ ^ 2 := hreal

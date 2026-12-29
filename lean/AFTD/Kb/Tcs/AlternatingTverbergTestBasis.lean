import AFTD.Prelude

/-!
# alternating_tverberg_test_basis

Topic: combinatorics   Node: a19ce486e274

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the insertion criterion on separated assignments.

A square matrix with nonnegative off-diagonal entries and row sums −1 spans the entire space by its rows. Every expansion of a strictly negative vector in those rows has all coefficients positive.
-/

set_option maxHeartbeats 3000000

/-- A square matrix with nonnegative off-diagonal entries and row sums −1 spans the entire space by its rows. Every expansion of a strictly negative vector in those rows has all coefficients positive. -/
theorem alternating_tverberg_test_basis {r : ℕ}
    (q : Fin r → Fin r → ℝ) (hs : ∀ i, ∑ j, q i j = -1)
    (hq : ∀ i j, j ≠ i → 0 ≤ q i j) :
    (∀ x : Fin r → ℝ, ∃ a : Fin r → ℝ, (∑ i, a i • q i) = x) ∧
    ∀ a : Fin r → ℝ, (∀ j, (∑ i, a i • q i) j < 0) → ∀ i, 0 < a i := by
  classical
  let M : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun a => ∑ i, a i • q i
      map_add' := by intro a b; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intro t a; simp [Finset.smul_sum,smul_smul] }
  have rep (a : Fin r → ℝ) (j : Fin r) : M a j = ∑ i, a i * q i j := by
    simp [M,Finset.sum_apply]
  have pos (a : Fin r → ℝ) (h : ∀ j, M a j ≤ 0) (i : Fin r) : 0 ≤ a i := by
    let S := Finset.univ.filter (fun j => a j < 0)
    have bound (j : Fin r) (hj : a j < 0) : (∑ k ∈ S, q j k) ≤ -1 := by
      rw [← hs j]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro k _ hk
      exact hq j k (by rintro rfl; exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))
    have term (j : Fin r) : 0 ≤ a j * ∑ k ∈ S, q j k := by
      by_cases hj : a j < 0
      · exact mul_nonneg_of_nonpos_of_nonpos hj.le (by linarith [bound j hj])
      · exact mul_nonneg (not_lt.mp hj) (Finset.sum_nonneg (fun k hk =>
          hq j k (by rintro rfl; exact hj (Finset.mem_filter.mp hk).2)))
    have hle : (∑ j, a j * ∑ k ∈ S, q j k) ≤ 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_nonpos fun k _ => (rep a k) ▸ h k
    by_contra! hneg
    exact (not_lt.mpr hle) (Finset.sum_pos' (fun j _ => term j)
      ⟨i,Finset.mem_univ _,mul_pos_of_neg_of_neg hneg (by linarith [bound i hneg])⟩)
  have inj : Function.Injective M := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro a h
    ext i
    have h₁ := pos a (by simp [h]) i
    have h₂ := pos (-a) (by simp [h]) i
    simp only [Pi.neg_apply] at h₂
    exact le_antisymm (neg_nonneg.mp h₂) h₁
  refine ⟨(LinearMap.injective_iff_surjective.mp inj),?_⟩
  intro a h i
  change ∀ j, M a j < 0 at h
  have H := pos a (fun j => (h j).le)
  refine (H i).lt_of_ne ?_
  intro e
  apply (h i).not_ge
  rw [rep]
  apply Finset.sum_nonneg
  intro j _
  by_cases hji : i = j
  · subst j; simp [← e]
  exact mul_nonneg (H j) (hq j i hji)

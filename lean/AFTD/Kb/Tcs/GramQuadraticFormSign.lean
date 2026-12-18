import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583VolterraGram

/-!
# gram_quadratic_form_sign

Topic: combinatorics   Node: 9590c9e2e5c6

Provenance: helper lemma. step towards constant_distance_potential_linear_programming_bound

A finite Gram factorization of a symmetric matrix makes its quadratic form nonnegative; a negative Gram factorization makes it nonpositive. In particular any zonal kernel with a Gram representation has nonnegative weighted quadratic form on unit vectors.
-/

open Finset

/-- Elementary sign of Gram quadratic forms, both orientations. -/
theorem gram_quadratic_form_sign {ι : Type} [Fintype ι] (F : ι → ι → ℝ) (w : ι → ℝ) :
    ((∃ n : ℕ, ∃ A : Fin n → ι → ℝ, ∀ i j, F i j = ∑ l, A l i * A l j) →
        0 ≤ ∑ i, ∑ j, w i * w j * F i j) ∧
      ((∃ n : ℕ, ∃ A : Fin n → ι → ℝ, ∀ i j, F i j = -∑ l, A l i * A l j) →
        (∑ i, ∑ j, w i * w j * F i j) ≤ 0) := by
  have pos (M : ι → ι → ℝ) (n : ℕ) (A : Fin n → ι → ℝ)
      (h : ∀ i j, M i j = ∑ l, A l i * A l j) :
      0 ≤ ∑ i, ∑ j, w i * w j * M i j := by
    have e : (∑ i, ∑ j, w i * w j * M i j) = ∑ l, (∑ i, w i * A l i)^2 := by
      simp_rw [h,mul_sum,sq,sum_mul_sum]
      simp_rw [sum_comm (s := (univ : Finset ι)) (t := (univ : Finset (Fin n)))]
      refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    rw [e]
    exact sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · rintro ⟨n,A,h⟩
    exact pos F n A h
  rintro ⟨n,A,h⟩
  have z := pos (fun i j => -F i j) n A (by intro i j; rw [h,neg_neg])
  simpa [sum_neg_distrib] using z

import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583ExpansionCoefficient
import AFTD.Kb.Tcs.Op3583RadialRec

/-!
# op3583_harmonic_polynomial

Topic: combinatorics   Node: aa8245d840d8

Provenance: helper lemma. OP-3583, arXiv:2612.17520, Conjecture 4.3. New comparison via radial transport and cancellation over all radii.

The angular modes in the shifted-power expansion are polynomial functions. Use strong induction, isolating the j=0 term with coefficient one by sum_range_succ' and assembling the remaining lower-order polynomials under a finite sum.
-/

lemma op3583_harmonic_polynomial_coeff_zero (d : ℝ) (m : ℕ) :
    op3583_expansion_coefficient d m 0 1 = 1 := by
  dsimp [op3583_expansion_coefficient, op3583_radial_rec]
  simp

open Polynomial Finset in
theorem op3583_harmonic_polynomial (d : ℝ) (p : ℕ) (H : ℕ → ℝ → ℝ)
    (hexp : ∀ m ≤ p, ∀ u : ℝ, (1-u)^m =
      ∑ j ∈ range (m+1), op3583_expansion_coefficient d m j 1 * H (m-j) u)
    (m : ℕ) (hm : m ≤ p) :
    ∃ P : ℝ[X], ∀ z, H m z = P.eval z := by
  revert m hm
  intro m
  induction' m using Nat.strong_induction_on with m ih
  intro hm
  have h_ind : ∀ k < m, ∃ P : ℝ[X], ∀ z, H k z = P.eval z := by
    intro k hk
    exact ih k hk (le_trans (le_of_lt hk) hm)
  have hQ_ex : ∀ j : ℕ, ∃ Q : ℝ[X], (j ∈ range m → ∀ z, H (m - (j + 1)) z = Q.eval z) := by
    intro j
    by_cases hj : j ∈ range m
    · rw [mem_range] at hj
      have hlt : m - (j + 1) < m := Nat.sub_lt_self (by omega) (by omega)
      obtain ⟨P, hP⟩ := h_ind (m - (j + 1)) hlt
      exact ⟨P, fun _ => hP⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose Q hQ using hQ_ex
  let P : ℝ[X] := (1 - X)^m - ∑ j ∈ range m, C (op3583_expansion_coefficient d m (j + 1) 1) * Q j
  use P
  intro z
  have hH : H m z = (1 - z)^m - ∑ j ∈ range m, op3583_expansion_coefficient d m (j + 1) 1 * H (m - (j + 1)) z := by
    have hsum := hexp m hm z
    rw [sum_range_succ'] at hsum
    rw [op3583_harmonic_polynomial_coeff_zero] at hsum
    simp only [Nat.sub_zero, one_mul] at hsum
    linarith
  rw [hH]
  simp only [P, eval_sub, eval_pow, eval_sub, eval_one, eval_X, eval_finsetSum, eval_mul, eval_C]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [hQ j hj]

import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# bonsai_packet_full_test

Topic: combinatorics   Node: 679c7d78d839

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2386, experiment 69778. Support lemma for the pole test.

Given an integer polynomial W in Y with coefficients in integer polynomials in X, some integer linear combination of its Y coefficients has X support containing the support of each coefficient.
-/

open Polynomial in
theorem bonsai_packet_full_test (W : Polynomial (Polynomial ℤ)) :
    ∃ c : ℕ → ℤ, ∀ i, (W.coeff i).support ⊆
      (∑ k ∈ W.support, C (c k) * W.coeff k).support := by
  classical
  let T : Finset ℕ := W.support.biUnion (fun k => (W.coeff k).support)
  let f : ℕ → Polynomial ℤ := fun j =>
    ∑ k ∈ W.support, Polynomial.C ((W.coeff k).coeff j) * Polynomial.X ^ k
  have hf_ne : ∀ j ∈ T, f j ≠ 0 := by
    intro j hj
    rw [Finset.mem_biUnion] at hj
    rcases hj with ⟨k0, hk0S, hjk0⟩
    have hcoeff : (f j).coeff k0 = (W.coeff k0).coeff j := by
      dsimp only [f]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k0]
      · simp
      · intro k hk hne
        simp [Polynomial.coeff_X_pow, Ne.symm hne]
      · intro hnot
        exact absurd hk0S hnot
    intro hzero
    have hzero_coeff : (f j).coeff k0 = 0 := by simp [hzero]
    have hjne : (W.coeff k0).coeff j ≠ 0 := Polynomial.mem_support_iff.mp hjk0
    exact hjne (hcoeff.symm.trans hzero_coeff)
  let F : Polynomial ℤ := ∏ j ∈ T, f j
  have hF_ne : F ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    exact hf_ne
  have hcard : (F.natDegree : Cardinal) < Cardinal.mk ℤ := by
    rw [Cardinal.mk_int]
    exact Cardinal.natCast_lt_aleph0
  obtain ⟨z, hz⟩ := Polynomial.exists_eval_ne_zero_of_natDegree_lt_card F hF_ne hcard
  have hz_j : ∀ j ∈ T, (f j).eval z ≠ 0 := by
    intro j hj
    have hprod : F.eval z = ∏ j ∈ T, (f j).eval z := by
      dsimp only [F]
      rw [Polynomial.eval_prod]
    rw [hprod] at hz
    exact (Finset.prod_ne_zero_iff.mp hz) j hj
  have hcoeff_eq : ∀ j : ℕ,
      (∑ k ∈ W.support, Polynomial.C (z ^ k) * W.coeff k).coeff j = (f j).eval z := by
    intro j
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul]
    dsimp only [f]
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X_pow]
    exact Finset.sum_congr rfl (fun k hk => mul_comm _ _)
  refine ⟨fun k => z ^ k, ?_⟩
  intro i j hj
  have hcoeff_ne : (W.coeff i).coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  have hi : i ∈ W.support := by
    rw [Polynomial.mem_support_iff]
    intro hzero
    simp [hzero] at hcoeff_ne
  have hjT : j ∈ T := Finset.mem_biUnion.mpr ⟨i, hi, hj⟩
  rw [Polynomial.mem_support_iff, hcoeff_eq j]
  exact hz_j j hjT

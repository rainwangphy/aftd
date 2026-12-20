import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiPacketFraction
import AFTD.Kb.Tcs.BonsaiRationalSimplePoleDegree

/-!
# bonsai_packet_denominator_center

Topic: combinatorics   Node: a6152b05930d

Provenance: helper lemma. OP-3598, arXiv:2612.18870, IN-2386, experiment 69951. Arithmetic input for bonsai_center_packet_separation.

For an integer polynomial W, the explicit denominator used in bonsai_packet_fraction is monic of degree the support size of W, its next coefficient is the negative sum of the support exponents, and it is coprime to the explicit numerator.
-/

open Polynomial in
theorem bonsai_packet_denominator_center (W : Polynomial ℤ) :
    let Q := bonsai_packet_fraction_Q W
    Q.Monic ∧ Q.natDegree = W.support.card ∧
    Q.nextCoeff = -((∑ i ∈ W.support, i : ℕ) : ℚ) ∧
    IsCoprime (bonsai_packet_fraction_P W) Q := by
  dsimp only
  have hQ : bonsai_packet_fraction_Q W =
      ∏ j ∈ W.support, (X - C (j : ℚ)) := by
    dsimp only [bonsai_packet_fraction_Q, bonsai_packet_fraction_S]
    rw [Finset.prod_image (f := fun a : ℚ => X - C a) (g := fun j : ℕ => (j : ℚ))]
    intro a ha b hb hab
    exact Nat.cast_injective hab
  have hfac : ∀ j ∈ W.support, (X - C (j : ℚ)).Monic := by
    intro j hj
    exact monic_X_sub_C (j : ℚ)
  have hmonic : (∏ j ∈ W.support, (X - C (j : ℚ))).Monic :=
    monic_prod_of_monic _ _ hfac
  have hdeg : (∏ j ∈ W.support, (X - C (j : ℚ))).natDegree = W.support.card := by
    rw [natDegree_prod_of_monic _ _ hfac]
    simp only [natDegree_X_sub_C, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp
  have hnext : (∏ j ∈ W.support, (X - C (j : ℚ))).nextCoeff =
      -((∑ i ∈ W.support, i : ℕ) : ℚ) := by
    rw [Monic.nextCoeff_prod _ _ hfac]
    simp only [nextCoeff_X_sub_C]
    rw [Finset.sum_neg_distrib, Nat.cast_sum]
  have hcop : IsCoprime (bonsai_packet_fraction_P W)
      (∏ j ∈ W.support, (X - C (j : ℚ))) := by
    apply IsCoprime.prod_right
    intro j hj
    rw [isCoprime_comm, (prime_X_sub_C (j : ℚ)).coprime_iff_not_dvd]
    intro hd
    rw [dvd_iff_isRoot] at hd
    exact (bonsai_packet_fraction_eval_P_ne_zero W j hj) hd
  rw [hQ]
  exact ⟨hmonic, hdeg, hnext, hcop⟩

import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiRationalSimplePoleDegree
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_packet_fraction

Topic: combinatorics   Node: d5434f61e477

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2386. Simple-pole test in experiments 69735 and 69775.

Given an integer polynomial W, its sum of coefficients divided by z minus the corresponding exponents agrees eventually at natural arguments z with the evaluation of a rational function f over the rationals of degree the size of the support. It also agrees eventually with the ratio of polynomials P,Q. The denominator Q is nonzero with rational roots exactly the support and P is nonzero there.
-/

open Polynomial Filter

noncomputable def bonsai_packet_fraction_S (W : Polynomial ℤ) : Finset ℚ :=
  Finset.image (fun (j : ℕ) => (j : ℚ)) W.support

noncomputable def bonsai_packet_fraction_Q (W : Polynomial ℤ) : ℚ[X] :=
  ∏ a ∈ bonsai_packet_fraction_S W, (X - C a)

noncomputable def bonsai_packet_fraction_P (W : Polynomial ℤ) : ℚ[X] :=
  ∑ j ∈ W.support, C (W.coeff j : ℚ) * ∏ k ∈ W.support.erase j, (X - C (k : ℚ))

lemma bonsai_packet_fraction_card_S (W : Polynomial ℤ) :
    (bonsai_packet_fraction_S W).card = W.support.card :=
  Finset.card_image_of_injective W.support Nat.cast_injective

lemma bonsai_packet_fraction_Q_ne_zero (W : Polynomial ℤ) :
    bonsai_packet_fraction_Q W ≠ 0 :=
  bonsai_rational_simple_pole_degree_Q_ne_zero (bonsai_packet_fraction_S W)

lemma bonsai_packet_fraction_eval_P_at_root (W : Polynomial ℤ) (j : ℕ) (hj : j ∈ W.support) :
    (bonsai_packet_fraction_P W).eval (j : ℚ) =
      (W.coeff j : ℚ) * ∏ k ∈ W.support.erase j, ((j : ℚ) - (k : ℚ)) := by
  dsimp [bonsai_packet_fraction_P]
  rw [eval_finsetSum]
  have h_single : ∀ i ∈ W.support, i ≠ j →
      eval (j : ℚ) (C (W.coeff i : ℚ) * ∏ k ∈ W.support.erase i, (X - C (k : ℚ))) = 0 := by
    intro i hi hij
    rw [eval_mul, eval_prod]
    have hj_in : j ∈ W.support.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
    have hzero : ∏ k ∈ W.support.erase i, eval (j : ℚ) (X - C (k : ℚ)) = 0 := by
      exact Finset.prod_eq_zero hj_in (by simp)
    rw [hzero, mul_zero]
  rw [Finset.sum_eq_single_of_mem j hj h_single]
  rw [eval_mul, eval_C, eval_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  simp

lemma bonsai_packet_fraction_eval_P_ne_zero (W : Polynomial ℤ) (j : ℕ) (hj : j ∈ W.support) :
    (bonsai_packet_fraction_P W).eval (j : ℚ) ≠ 0 := by
  rw [bonsai_packet_fraction_eval_P_at_root W j hj]
  apply mul_ne_zero
  · have hc : W.coeff j ≠ 0 := mem_support_iff.mp hj
    exact_mod_cast hc
  · rw [Finset.prod_ne_zero_iff]
    intro k hk
    rw [Finset.mem_erase] at hk
    intro h_eq
    have : (j : ℚ) = (k : ℚ) := sub_eq_zero.mp h_eq
    have : j = k := Nat.cast_injective this
    exact hk.1 this.symm

lemma bonsai_packet_fraction_natDegree_P_le (W : Polynomial ℤ) :
    (bonsai_packet_fraction_P W).natDegree ≤ (bonsai_packet_fraction_S W).card := by
  dsimp [bonsai_packet_fraction_P]
  rw [bonsai_packet_fraction_card_S]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have h_mul := natDegree_mul_le (p := C (W.coeff j : ℚ)) (q := ∏ k ∈ W.support.erase j, (X - C (k : ℚ)))
  rw [natDegree_C, zero_add] at h_mul
  refine h_mul.trans ?_
  refine (natDegree_prod_le (W.support.erase j) (fun k => X - C (k : ℚ))).trans ?_
  simp only [natDegree_X_sub_C, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact Finset.card_erase_le

lemma bonsai_packet_fraction_eval_Q_eq_prod (W : Polynomial ℤ) (z : ℚ) :
    (bonsai_packet_fraction_Q W).eval z = ∏ j ∈ W.support, (z - (j : ℚ)) := by
  dsimp [bonsai_packet_fraction_Q]
  rw [eval_prod]
  have h_inj : Set.InjOn (fun (j : ℕ) => (j : ℚ)) ↑W.support := by
    intro x _ y _ hxy
    exact Nat.cast_injective hxy
  rw [bonsai_packet_fraction_S, Finset.prod_image h_inj]
  simp

lemma bonsai_packet_fraction_eval_P_div_Q (W : Polynomial ℤ) (z : ℚ) (hz : ∀ j ∈ W.support, z ≠ (j : ℚ)) :
    (bonsai_packet_fraction_P W).eval z / (bonsai_packet_fraction_Q W).eval z =
      ∑ j ∈ W.support, (W.coeff j : ℚ) / (z - (j : ℚ)) := by
  dsimp [bonsai_packet_fraction_P]
  rw [eval_finsetSum]
  have h_term : ∀ j ∈ W.support,
      eval z (C (W.coeff j : ℚ) * ∏ k ∈ W.support.erase j, (X - C (k : ℚ))) =
      (W.coeff j : ℚ) * ∏ k ∈ W.support.erase j, (z - (k : ℚ)) := by
    intro j hj
    rw [eval_mul, eval_C, eval_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    simp
  rw [Finset.sum_congr rfl h_term]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [bonsai_packet_fraction_eval_Q_eq_prod]
  have h_prod_split := (Finset.mul_prod_erase W.support (fun k => z - (k : ℚ)) hj).symm
  rw [h_prod_split]
  have h_rem_ne : ∏ k ∈ W.support.erase j, (z - (k : ℚ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k hk
    have hk_supp := Finset.mem_of_mem_erase hk
    exact sub_ne_zero.mpr (hz k hk_supp)
  exact mul_div_mul_right (W.coeff j : ℚ) (z - (j : ℚ)) h_rem_ne

lemma bonsai_packet_fraction_eval_ratfunc (P Q : ℚ[X]) (hQ : Q ≠ 0) (z : ℚ) (hz : Q.eval z ≠ 0) :
    let f := algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) Q
    RatFunc.eval (RingHom.id ℚ) z f = P.eval z / Q.eval z := by
  intro f
  have h_cross : f.num * Q = P * f.denom := (RatFunc.num_mul_eq_mul_denom_iff hQ).mpr rfl
  have hdvd : f.denom ∣ Q := RatFunc.denom_div_dvd P Q
  obtain ⟨R, hR⟩ := hdvd
  have h_denom_ne : f.denom.eval z ≠ 0 := by
    intro h0
    have : Q.eval z = 0 := by rw [hR, eval_mul, h0, zero_mul]
    exact hz this
  have heval : (f.num * Q).eval z = (P * f.denom).eval z := by rw [h_cross]
  rw [eval_mul, eval_mul] at heval
  have h_eval_f : RatFunc.eval (RingHom.id ℚ) z f = f.num.eval z / f.denom.eval z := by
    simp [RatFunc.eval, eval₂_id]
  rw [h_eval_f]
  exact div_eq_div_iff h_denom_ne hz |>.mpr heval

open Polynomial Filter in
theorem bonsai_packet_fraction (W : Polynomial ℤ) :
    ∃ (f : RatFunc ℚ) (P Q : ℚ[X]), Q ≠ 0 ∧
      max f.num.natDegree f.denom.natDegree = W.support.card ∧
      (∀ z : ℚ, Q.eval z = 0 → ∃ j ∈ W.support, z = j) ∧
      (∀ j ∈ W.support, Q.eval (j:ℚ) = 0 ∧ P.eval (j:ℚ) ≠ 0) ∧
      ∀ᶠ z : ℕ in atTop,
        let u := ∑ j ∈ W.support, (W.coeff j : ℚ) / ((z:ℚ) - j)
        RatFunc.eval (RingHom.id ℚ) (z:ℚ) f = u ∧ P.eval (z:ℚ)/Q.eval (z:ℚ) = u := by
  let P := bonsai_packet_fraction_P W
  let Q := bonsai_packet_fraction_Q W
  let f := algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) Q
  refine ⟨f, P, Q, bonsai_packet_fraction_Q_ne_zero W, ?_, ?_, ?_, ?_⟩
  · have hp := bonsai_packet_fraction_natDegree_P_le W
    have hP_roots : ∀ a ∈ bonsai_packet_fraction_S W, P.eval a ≠ 0 := by
      intro a ha
      rw [bonsai_packet_fraction_S, Finset.mem_image] at ha
      obtain ⟨j, hj, rfl⟩ := ha
      exact bonsai_packet_fraction_eval_P_ne_zero W j hj
    have h_deg := bonsai_rational_simple_pole_degree (bonsai_packet_fraction_S W) P hp hP_roots
    rwa [bonsai_packet_fraction_card_S] at h_deg
  · intro z hz
    rw [bonsai_packet_fraction_eval_Q_eq_prod] at hz
    obtain ⟨j, hj, hzj⟩ := Finset.prod_eq_zero_iff.mp hz
    simp only [sub_eq_zero] at hzj
    exact ⟨j, hj, hzj⟩
  · intro j hj
    have ha : (j:ℚ) ∈ bonsai_packet_fraction_S W := by
      rw [bonsai_packet_fraction_S, Finset.mem_image]
      exact ⟨j, hj, rfl⟩
    refine ⟨bonsai_rational_simple_pole_degree_eval_Q_of_mem (bonsai_packet_fraction_S W) ha,
            bonsai_packet_fraction_eval_P_ne_zero W j hj⟩
  · have h_top : ∀ᶠ (z : ℕ) in atTop, W.natDegree < z := eventually_gt_atTop W.natDegree
    filter_upwards [h_top] with z hz
    intro u
    have hz_ne : ∀ j ∈ W.support, (z : ℚ) ≠ (j : ℚ) := by
      intro j hj
      have hj_le : j ≤ W.natDegree := le_natDegree_of_mem_supp j hj
      have hz_gt : j < z := hj_le.trans_lt hz
      exact_mod_cast hz_gt.ne'
    have h_PQ := bonsai_packet_fraction_eval_P_div_Q W (z : ℚ) hz_ne
    have hQ_eval_ne : Q.eval (z : ℚ) ≠ 0 := by
      rw [bonsai_packet_fraction_eval_Q_eq_prod, Finset.prod_ne_zero_iff]
      intro j hj
      exact sub_ne_zero.mpr (hz_ne j hj)
    have h_f := bonsai_packet_fraction_eval_ratfunc P Q (bonsai_packet_fraction_Q_ne_zero W) (z : ℚ) hQ_eval_ne
    rw [h_PQ] at h_f
    exact ⟨h_f, h_PQ⟩

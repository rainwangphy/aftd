import AFTD.Prelude
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_rational_simple_pole_degree

Topic: combinatorics   Node: 9129a0d093eb

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2386, experiment 69735. Degree input for bonsai_rational_packet_affine.

For a finite set of rational poles S, let Q be the product of the corresponding monic linear factors. For a rational polynomial P of degree at most the cardinality of S and nonzero at each pole, the rational function P/Q has degree exactly the cardinality of S, where degree is the maximum of the natural degrees of the reduced numerator and denominator.
-/

open Polynomial

lemma bonsai_rational_simple_pole_degree_Q_monic (S : Finset ℚ) : Monic (∏ a ∈ S, (X - C a)) :=
  monic_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)

lemma bonsai_rational_simple_pole_degree_Q_ne_zero (S : Finset ℚ) : (∏ a ∈ S, (X - C a)) ≠ 0 :=
  (bonsai_rational_simple_pole_degree_Q_monic S).ne_zero

lemma bonsai_rational_simple_pole_degree_Q_natDegree (S : Finset ℚ) :
    (∏ a ∈ S, (X - C a)).natDegree = S.card := by
  rw [natDegree_prod _ _ (fun a _ => X_sub_C_ne_zero a)]
  simp

lemma bonsai_rational_simple_pole_degree_eval_Q_of_mem (S : Finset ℚ) {a : ℚ} (ha : a ∈ S) :
    eval a (∏ x ∈ S, (X - C x)) = 0 := by
  rw [eval_prod, Finset.prod_eq_zero ha]
  simp

open Polynomial in
theorem bonsai_rational_simple_pole_degree (S : Finset ℚ) (P : ℚ[X])
    (hp : P.natDegree ≤ S.card) (h : ∀ a ∈ S, P.eval a ≠ 0) :
    let Q := ∏ a ∈ S, (X-C a)
    let f := algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) Q
    max f.num.natDegree f.denom.natDegree = S.card := by
  intro Q f
  have hQ_ne : Q ≠ 0 := bonsai_rational_simple_pole_degree_Q_ne_zero S
  have hQ_deg : Q.natDegree = S.card := bonsai_rational_simple_pole_degree_Q_natDegree S
  have h_cross : f.num * Q = P * f.denom := by
    exact (RatFunc.num_mul_eq_mul_denom_iff hQ_ne).mpr rfl
  have h_denom_root : ∀ a ∈ S, f.denom.eval a = 0 := by
    intro a ha
    have heval : (f.num * Q).eval a = (P * f.denom).eval a := by rw [h_cross]
    rw [eval_mul, eval_mul, bonsai_rational_simple_pole_degree_eval_Q_of_mem S ha, mul_zero] at heval
    have hPa : P.eval a ≠ 0 := h a ha
    cases mul_eq_zero.mp heval.symm with
    | inl h1 => exact (hPa h1).elim
    | inr h2 => exact h2
  have h_denom_ge : S.card ≤ f.denom.natDegree := by
    apply card_le_degree_of_subset_roots
    intro a ha
    rw [mem_roots (RatFunc.denom_ne_zero f), IsRoot.def]
    exact h_denom_root a ha
  have h_denom_le : f.denom.natDegree ≤ S.card := by
    have hdvd : f.denom ∣ Q := RatFunc.denom_div_dvd P Q
    have hle := natDegree_le_of_dvd hdvd hQ_ne
    rwa [hQ_deg] at hle
  have h_denom_eq : f.denom.natDegree = S.card := le_antisymm h_denom_le h_denom_ge
  have h_num_le : f.num.natDegree ≤ S.card := by
    by_cases hP : P = 0
    · subst hP
      have hf : f = 0 := by
        change algebraMap ℚ[X] (RatFunc ℚ) 0 / algebraMap ℚ[X] (RatFunc ℚ) Q = 0
        simp
      have hnum : f.num = 0 := by rw [hf, RatFunc.num_zero]
      rw [hnum, natDegree_zero]
      exact Nat.zero_le _
    · have hPf : P * f.denom ≠ 0 := mul_ne_zero hP (RatFunc.denom_ne_zero f)
      have hnumQ : f.num * Q ≠ 0 := by rw [h_cross]; exact hPf
      have hnum : f.num ≠ 0 := left_ne_zero_of_mul hnumQ
      have hdeg : (f.num * Q).natDegree = (P * f.denom).natDegree := by rw [h_cross]
      rw [natDegree_mul hnum hQ_ne, natDegree_mul hP (RatFunc.denom_ne_zero f)] at hdeg
      rw [hQ_deg, h_denom_eq] at hdeg
      have h_num_deg : f.num.natDegree = P.natDegree := Nat.add_right_cancel hdeg
      rw [h_num_deg]
      exact hp
  rw [h_denom_eq]
  exact max_eq_right h_num_le

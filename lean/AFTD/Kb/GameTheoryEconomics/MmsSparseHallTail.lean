import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsQuadraticClassPacking

/-!
# mms_sparse_hall_tail

Topic: fair_division   Node: b2a122ec8958

Provenance: helper lemma. OP-4106, IN-2760. Helper for mms_sparse_permutation, the shared-good step of the half-MMS campaign. See state/campaigns/subadditive_half_mms/permutation.md. The parameters are from experiments 78997 and 79711.

Take nonnegative weights on a finite space and a finite family of rows, each with 200 tests. Let x be positive and at most 51/100. If for every subset of tests the total weight of outcomes passing all of them is at most x to the size of the subset, the weight of outcomes passing at least 180 tests in every row is at most (9^200 / 8^180 times x^180) to the number of rows.
-/

set_option maxHeartbeats 1000000 in
open scoped Classical in
open Finset MmsBids in
theorem mms_sparse_hall_tail {Z A : Type} [Fintype Z] [Fintype A]
    (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z) (D : Z → A → Fin 200 → Prop)
    {x : ℝ} (hx : 0 < x) (hxl : x ≤ 51/100)
    (h : ∀ S : Finset (A × Fin 200),
      (∑ z, w z * ind (∀ e ∈ S, D z e.1 e.2)) ≤ x^S.card) :
    (∑ z, w z * ind (∀ i, 180 ≤ (univ.filter (D z i)).card)) ≤
      (9^200 / 8^180 * x^180)^Fintype.card A := by
  let q : ℝ := 8/x
  have qp : 0 < q := by unfold q; positivity
  have q1 : 1 ≤ q := by
    unfold q
    rw [le_div_iff₀ hx]
    linarith
  let F (z : Z) (e : A × Fin 200) := q * ind (D z e.1 e.2)
  let M (z : Z) := ∏ e, (1 + F z e)
  have part (z : Z) (S : Finset (A × Fin 200)) :
      ∏ e ∈ S, F z e = ind (∀ e ∈ S, D z e.1 e.2) * q^S.card := by
    by_cases a : ∀ e ∈ S, D z e.1 e.2
    · rw [ind_true a,one_mul,← prod_const]
      exact prod_congr rfl fun e he => by simp only [F,ind_true (a e he),mul_one]
    · have z0 : ind (∀ e ∈ S, D z e.1 e.2) = 0 := by unfold ind; rw [if_neg a]
      rw [z0,zero_mul]
      push Not at a
      obtain ⟨e,he,ne⟩ := a
      exact prod_eq_zero he (by simp [F,ind,ne])
  have term (S : Finset (A × Fin 200)) :
      ∑ z, w z * (∏ e ∈ S, F z e) ≤ ∏ _e ∈ S, (8:ℝ) := by
    simp only [part,← mul_assoc,← sum_mul,prod_const]
    refine (mul_le_mul_of_nonneg_right (h S) (pow_nonneg qp.le _)).trans ?_
    rw [← mul_pow,show x*q = 8 by unfold q; field_simp]
  have moment : (∑ z, w z * M z) ≤ ((9:ℝ)^200)^Fintype.card A := by
    calc
      _ = ∑ S ∈ (univ : Finset (A × Fin 200)).powerset,
            ∑ z, w z * (∏ e ∈ S, F z e) := by
          simp only [M,prod_one_add,mul_sum]
          rw [sum_comm]
      _ ≤ ∑ S ∈ (univ : Finset (A × Fin 200)).powerset,
            ∏ _e ∈ S, (8:ℝ) := sum_le_sum fun S _ => term S
      _ = ((9:ℝ)^200)^Fintype.card A := by
          rw [← prod_one_add (f:=fun _ : A × Fin 200 => (8:ℝ)),
            show (1:ℝ)+8 = 9 by norm_num, Fintype.prod_prod_type]
          simp only [prod_const,card_univ,Fintype.card_fin]
  have row (z : Z) (i : A) (hi : 180 ≤ (univ.filter (D z i)).card) :
      q^180 ≤ ∏ j : Fin 200, (1 + F z (i,j)) := by
    calc
      _ ≤ q ^ (univ.filter (D z i)).card := pow_le_pow_right₀ q1 hi
      _ = ∏ j : Fin 200, (if D z i j then q else 1) := by
        rw [← prod_filter,prod_const]
      _ ≤ _ := by
        refine prod_le_prod (fun j _ => ?_) (fun j _ => ?_)
        · split <;> positivity
        · by_cases d : D z i j
          · simp [F,ind,d]
          · simp [F,ind,d]
  have point (z : Z) :
      ind (∀ i, 180 ≤ (univ.filter (D z i)).card) *
        (q^180)^Fintype.card A ≤ M z := by
    by_cases a : ∀ i, 180 ≤ (univ.filter (D z i)).card
    · rw [ind_true a,one_mul]
      unfold M
      rw [Fintype.prod_prod_type]
      rw [show (q^180)^Fintype.card A = ∏ _i : A, q^180 by rw [prod_const,card_univ]]
      exact prod_le_prod (fun _ _ => by positivity) (fun i _ => row z i (a i))
    · have z0 : ind (∀ i, 180 ≤ (univ.filter (D z i)).card) = 0 := by unfold ind; rw [if_neg a]
      rw [z0,zero_mul]
      exact prod_nonneg fun _ _ => add_nonneg (by norm_num) (mul_nonneg qp.le (ind_nonneg _))
  have factor : (9:ℝ)^200 / 8^180 * x^180 = 9^200 / q^180 := by
    unfold q
    rw [div_pow,div_div_eq_mul_div,div_mul_eq_mul_div]
  rw [factor,div_pow,le_div_iff₀ (by positivity),sum_mul]
  refine le_trans ?_ moment
  exact sum_le_sum fun z _ => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (point z) (hw z)

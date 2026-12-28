import AFTD.Prelude

/-!
# balanced_chain_grid_filter

Topic: combinatorics   Node: ba3b82332caa

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The grid mixes product measures to estimate the chance of exact balance at several nested ranks.

For independent positive labels with site probabilities p, let T and U be events. Suppose membership in T implies membership in U whenever each of a family F of subset counts differs from its mean by at most 2tn, on n labels with 0<t≤1. Then the probability of T exceeds that of U by at most twice the size of F times exp(−t²n).
-/

open Finset in
theorem balanced_chain_bernoulli_product {n : ℕ} (A B : Fin n → ℝ) :
    (∑ Z : Finset (Fin n), ∏ i, if i ∈ Z then A i else B i) =
      ∏ i, (A i + B i) := by
  rw [Fintype.prod_add]
  refine sum_congr rfl ?_
  intro Z _
  rw [← prod_mul_prod_compl Z (fun i => if i ∈ Z then A i else B i)]
  exact congrArg₂ (· * ·) (prod_congr rfl fun i hi => if_pos hi)
    (prod_congr rfl fun i hi => if_neg (mem_compl.mp hi))

open Finset in
set_option maxHeartbeats 1500000 in
theorem balanced_chain_exponential_mass {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (X : Finset (Fin n)) (t : ℝ) (ht : |t| ≤ 1) :
    (∑ Z : Finset (Fin n), (∏ i, if i ∈ Z then p i else 1-p i) *
      Real.exp (t * (((X ∩ Z).card : ℝ) - ∑ i ∈ X, p i))) ≤
      Real.exp (t^2 * n) := by
  let u (i : Fin n) := if i ∈ X then t else 0
  let A (i) := p i * Real.exp (u i * (1 - p i))
  let B (i) := (1-p i) * Real.exp (u i * (-p i))
  have single (x : ℝ) (hx : |x| ≤ |t|) : Real.exp x ≤ 1 + x + t^2 := by
    have e := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hx.trans ht))).2
    have sq : x^2 ≤ t^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
    linarith only [sq,e]
  have upper (i) : A i + B i ≤ Real.exp (t^2) := by
    obtain ⟨lo,hi⟩ := hp i
    have h1 : |u i| ≤ |t| := by unfold u; split <;> simp
    have h2 : |u i * (1 - p i)| ≤ |t| := by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hi)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith only [lo])).trans h1
    have h3 : |u i * -p i| ≤ |t| := by
      rw [abs_mul,abs_neg,abs_of_nonneg lo]
      exact (mul_le_of_le_one_right (abs_nonneg _) hi).trans h1
    apply le_trans _ (Real.add_one_le_exp (t^2))
    unfold A B
    linarith only [mul_le_mul_of_nonneg_left (single _ h2) lo,
      mul_le_mul_of_nonneg_left (single _ h3) (sub_nonneg.mpr hi)]
  have transform (Z : Finset (Fin n)) :
      (∏ i, if i ∈ Z then p i else 1-p i) * Real.exp (t * (((X ∩ Z).card : ℝ) - ∑ i ∈ X, p i)) =
        ∏ i, if i ∈ Z then A i else B i := by
    have ex : t * (((X ∩ Z).card : ℝ) - ∑ i ∈ X, p i) =
        ∑ i, ((if i ∈ Z then u i else 0) - u i * p i) := by
      have s1 : (∑ i, if i ∈ Z then u i else 0) = ((X ∩ Z).card : ℝ) * t := by
        rw [← sum_filter,filter_mem_eq_inter,univ_inter]
        unfold u
        rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,nsmul_eq_mul]
      have s2 : (∑ i, u i * p i) = t * ∑ i ∈ X, p i := by
        unfold u
        simp only [ite_mul,zero_mul]
        rw [← sum_filter,filter_mem_eq_inter,univ_inter,mul_sum]
      rw [sum_sub_distrib,s1,s2]
      ring
    rw [ex,Real.exp_sum,← prod_mul_distrib]
    refine prod_congr rfl ?_
    intro i _
    by_cases h : i ∈ Z
    · simp only [h,if_pos,A,mul_sub,mul_one]
    · simp only [if_neg h,B,mul_neg,zero_sub]
  simp_rw [transform]
  rw [balanced_chain_bernoulli_product]
  calc
    _ ≤ ∏ _i : Fin n, Real.exp (t^2) := by
      refine prod_le_prod ?_ (fun i _ => upper i)
      intro i _
      exact add_nonneg (mul_nonneg (hp i).1 (Real.exp_pos _).le)
        (mul_nonneg (sub_nonneg.mpr (hp i).2) (Real.exp_pos _).le)
    _ = _ := by rw [prod_const,card_univ,Fintype.card_fin,← Real.exp_nat_mul,mul_comm]

open Finset in
set_option maxHeartbeats 1250000 in
theorem balanced_chain_grid_tail {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (X : Finset (Fin n)) (t : ℝ)
    (tp : 0 < t) (tu : t ≤ 1) :
    (∑ Z ∈ univ.filter (fun Z : Finset (Fin n) =>
      2*t*n ≤ |((X ∩ Z).card : ℝ) - ∑ i ∈ X, p i|), ∏ i, if i ∈ Z then p i else 1-p i) ≤
      2 * Real.exp (-(t^2)*n) := by
  let mass (Z : Finset (Fin n)) := ∏ i, if i ∈ Z then p i else 1-p i
  let err (Z : Finset (Fin n)) := ((X ∩ Z).card : ℝ) - ∑ i ∈ X, p i
  let T := univ.filter (fun Z => 2*t*n ≤ |err Z|)
  have nn (Z) : 0 ≤ mass Z := by
    refine prod_nonneg ?_
    intro i _
    split
    · exact (hp i).1
    · exact sub_nonneg.mpr (hp i).2
  have h : (∑ Z ∈ T, mass Z) * Real.exp (2*t^2*n) ≤ 2 * Real.exp (t^2*n) := by
    calc
      _ ≤ ∑ Z ∈ T, (mass Z * Real.exp (t * err Z) + mass Z * Real.exp (-t * err Z)) := by
        rw [sum_mul]
        refine sum_le_sum ?_
        intro Z hz
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (nn Z)
        have a := mul_le_mul_of_nonneg_left (mem_filter.mp hz).2 tp.le
        rcases le_total 0 (err Z) with h|h
        · rw [abs_of_nonneg h] at a
          exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by linarith only [a]))
            (Real.exp_pos _).le
        · rw [abs_of_nonpos h] at a
          exact le_add_of_nonneg_of_le (Real.exp_pos _).le
            (Real.exp_le_exp.mpr (by linarith only [a]))
      _ ≤ ∑ Z, (mass Z * Real.exp (t * err Z) + mass Z * Real.exp (-t * err Z)) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun Z _ _ =>
          add_nonneg (mul_nonneg (nn Z) (Real.exp_pos _).le)
            (mul_nonneg (nn Z) (Real.exp_pos _).le))
      _ ≤ _ := by
        rw [sum_add_distrib,two_mul]
        refine add_le_add (balanced_chain_exponential_mass p hp X t (by rwa [abs_of_pos tp])) ?_
        simpa only [neg_sq] using balanced_chain_exponential_mass p hp X (-t)
          (by rwa [abs_neg,abs_of_pos tp])
  apply (mul_le_mul_iff_left₀ (Real.exp_pos (2*t^2*n))).mp
  rw [mul_assoc 2 (Real.exp _),← Real.exp_add,show -(t^2)*(n:ℝ)+2*t^2*n = t^2*n by ring]
  exact h

open Finset in
set_option maxHeartbeats 900000 in
theorem balanced_chain_grid_union {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (F : Finset (Finset (Fin n)))
    (t : ℝ) (tp : 0 < t) (tu : t ≤ 1) (T : Finset (Finset (Fin n)))
    (ht : ∀ Z ∈ T, ∃ X ∈ F, 2*t*n ≤ |((X ∩ Z).card : ℝ) - ∑ i ∈ X, p i|) :
    (∑ Z ∈ T, ∏ i, if i ∈ Z then p i else 1-p i) ≤
      F.card * (2 * Real.exp (-(t^2)*n)) := by
  let mass (Z : Finset (Fin n)) := ∏ i, if i ∈ Z then p i else 1-p i
  let val (X Z : Finset (Fin n)) :=
    if 2*t*n ≤ |((X ∩ Z).card : ℝ) - ∑ i ∈ X, p i| then mass Z else 0
  have nn (X Z) : 0 ≤ val X Z := by
    unfold val
    split
    · refine prod_nonneg ?_
      intro i _
      split
      · exact (hp i).1
      · exact sub_nonneg.mpr (hp i).2
    exact le_rfl
  calc
    _ ≤ ∑ Z ∈ T, ∑ X ∈ F, val X Z := by
      refine sum_le_sum ?_
      intro Z hz
      obtain ⟨X,hx,h⟩ := ht Z hz
      apply le_trans _ (single_le_sum (f := fun X => val X Z) (fun Y _ => nn Y Z) hx)
      exact (if_pos h).symm.le
    _ ≤ ∑ Z, ∑ X ∈ F, val X Z :=
      sum_le_sum_of_subset_of_nonneg (subset_univ T)
        (fun Z _ _ => sum_nonneg (fun X _ => nn X Z))
    _ ≤ ∑ _X ∈ F, 2 * Real.exp (-(t^2)*n) := by
      rw [sum_comm]
      refine sum_le_sum ?_
      intro X _
      unfold val
      rw [← sum_filter]
      exact balanced_chain_grid_tail p hp X t tp tu
    _ = _ := by rw [sum_const,nsmul_eq_mul]

open Finset in
set_option maxHeartbeats 1000000 in
theorem balanced_chain_grid_filter {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (F : Finset (Finset (Fin n)))
    (t : ℝ) (tp : 0 < t) (tu : t ≤ 1) (T U : Finset (Finset (Fin n)))
    (ht : ∀ Z ∈ T, (∀ X ∈ F, |((X ∩ Z).card : ℝ) - ∑ i ∈ X, p i| ≤ 2*t*n) → Z ∈ U) :
    (∑ Z ∈ T, ∏ i, if i ∈ Z then p i else 1-p i) ≤
      (∑ Z ∈ U, ∏ i, if i ∈ Z then p i else 1-p i) +
      F.card * (2 * Real.exp (-(t^2)*n)) := by
  let mass (Z : Finset (Fin n)) := ∏ i, if i ∈ Z then p i else 1-p i
  have bad : ∀ Z ∈ T \ U, ∃ X ∈ F, 2*t*n ≤ |((X ∩ Z).card : ℝ) - ∑ i ∈ X, p i| := by
    intro Z hz
    obtain ⟨hZ,hU⟩ := mem_sdiff.mp hz
    by_contra! h
    exact hU (ht Z hZ (fun X hx => (h X hx).le))
  have sub : T ⊆ U ∪ (T \ U) := by
    intro Z hZ
    by_cases h : Z ∈ U
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hZ,h⟩)
  have dis : Disjoint U (T \ U) := by
    exact disjoint_left.mpr fun Z hz h => (mem_sdiff.mp h).2 hz
  calc
    _ ≤ ∑ Z ∈ U ∪ (T \ U), mass Z := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro Z _ _
      refine prod_nonneg ?_
      intro i _
      split
      · exact (hp i).1
      · exact sub_nonneg.mpr (hp i).2
    _ ≤ _ := by rw [sum_union dis]; exact add_le_add le_rfl (balanced_chain_grid_union p hp F t tp tu _ bad)

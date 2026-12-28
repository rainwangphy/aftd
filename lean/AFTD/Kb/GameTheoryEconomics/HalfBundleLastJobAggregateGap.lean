import AFTD.Prelude

/-!
# half_bundle_last_job_aggregate_gap

Topic: fair_division   Node: 88ef72d475fa

Provenance: helper lemma. OP-4146, IN-3199 campaign harvest. Multiple-price scheduling in deadlines.md. Experiments 83984 and 86161.

There is one job of length four, deadline seven and weight five, one unit job with deadline seven and weight six, and seven unit jobs with deadline ten and weight one. Lengths sum to twelve. The respective budgets 11/70, 1/7 and 1/10 are positive and sum to one. Each deadline lies between its job length and the sum of the other lengths. At budget x a job has fluid reward equal to its weight times the minimum of one and x times the deadline divided by length. The target of 6/7 of the fluid total is 345/28. Both the aggregate sum of weights times deadlines divided by twelve and every last-job induction bound are strictly below the target. For the latter, omit the last job and allow arbitrary nonnegative fresh budgets of sum at most one. Give each remaining job its full weight if its deadline exceeds the total length of the other remaining jobs, and 6/7 of its new fluid reward otherwise.
-/

open Finset
set_option maxHeartbeats 2500000
namespace HalfBudgetGap
noncomputable section

def k (i : Fin 9) : ℝ := if i.val = 0 then 4 else 1
def d (i : Fin 9) : ℝ := if i.val ≤ 1 then 7 else 10
def w (i : Fin 9) : ℝ := if i.val = 0 then 5 else if i.val = 1 then 6 else 1
def b (i : Fin 9) : ℝ := if i.val = 0 then 11/70 else if i.val = 1 then 1/7 else 1/10

def fluid (i : Fin 9) (x : ℝ) : ℝ := w i * min 1 (d i * x / k i)

def child (r : Fin 9) (x : Fin 9 → ℝ) (i : Fin 9) : ℝ :=
  if i = r then 0 else if 12 - k r - k i < d i then w i else 6/7 * fluid i (x i)

def extra (i : Fin 9) : ℝ := if i.val = 0 then 0 else if i.val = 1 then 19/4 else 1/8

lemma major (i : Fin 9) (z : ℝ) : fluid i z ≤ (35/4)*z + extra i := by
  by_cases h : i.val = 0
  · simp only [fluid,w,d,k,extra,if_pos h,if_pos (show i.val ≤ 1 by omega)]
    linarith only [min_le_right (1 : ℝ) (7*z/4)]
  by_cases h' : i.val = 1
  · simp only [fluid,w,d,k,extra,if_neg h,if_pos h',if_pos (show i.val ≤ 1 by omega),div_one]
    linarith only [min_le_left (1 : ℝ) (7*z), min_le_right (1 : ℝ) (7*z)]
  simp only [fluid,w,d,k,extra,if_neg h,if_neg h',if_neg (show ¬ i.val ≤ 1 by omega),div_one]
  linarith only [min_le_left (1 : ℝ) (10*z), min_le_right (1 : ℝ) (10*z)]

lemma short (r : Fin 9) (hr : r.val ≠ 0) (x : Fin 9 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : ∑ i, x i ≤ 1) : ∑ i, child r x i < 345/28 := by
  have row (i : Fin 9) :
      child r x i ≤ 6/7 * (35/4 * x i + extra i) - (if i = r then 3/28 else 0) := by
    by_cases h : i = r
    · subst i
      by_cases h1 : r.val = 1 <;> simp [child,extra,hr,h1] <;> linarith only [hx r]
    have hd : ¬12 - k r - k i < d i := by
      simp only [k,d,if_neg hr]
      split_ifs <;> norm_num <;> omega
    simp only [child,if_neg h,if_neg hd,sub_zero]
    exact mul_le_mul_of_nonneg_left (major i (x i)) (by norm_num)
  have h := sum_le_sum (s := univ) fun i _ => row i
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, ← mul_sum] at h
  have ht : ∑ i, extra i = 45/8 := by norm_num [Fin.sum_univ_succ,extra]
  have hd : (∑ i : Fin 9, if i = r then (3/28 : ℝ) else 0) = 3/28 := by simp
  rw [hd, ht] at h
  linarith only [hs,h]

lemma long (x : Fin 9 → ℝ) : ∑ i, child 0 x i < 345/28 := by
  have row (i : Fin 9) :
      child 0 x i ≤ (if i.val = 0 then 0 else if i.val = 1 then 36/7 else 1) := by
    by_cases h : i = 0
    · subst i
      norm_num [child]
    have h0 : i.val ≠ 0 := fun e => h (Fin.ext e)
    by_cases h1 : i.val = 1
    · norm_num [child,h,k,d,w,fluid,h0,h1]
      linarith only [min_le_left (1 : ℝ) (7*x i)]
    norm_num [child,h,k,d,w,h0,h1,show ¬ i.val ≤ 1 by omega]
  refine lt_of_le_of_lt (sum_le_sum (s := univ) fun i _ => row i) ?_
  norm_num [Fin.sum_univ_succ]

end
end HalfBudgetGap

open HalfBudgetGap

theorem half_bundle_last_job_aggregate_gap :
    (∑ i, k i) = 12 ∧ (∑ i, b i) = 1 ∧ (∀ i, 0 < b i ∧ k i ≤ d i ∧ d i ≤ 12 - k i) ∧
    6/7 * (∑ i, fluid i (b i)) = 345/28 ∧
    (∑ i, w i * d i / 12) < 345/28 ∧
    ∀ (r : Fin 9) (x : Fin 9 → ℝ), (∀ i, 0 ≤ x i) → (∑ i, x i) ≤ 1 →
      (∑ i, child r x i) < 345/28 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · norm_num [Fin.sum_univ_succ,k]
  · norm_num [Fin.sum_univ_succ,b]
  · intro i
    fin_cases i <;> norm_num [k,d,b]
  · norm_num [Fin.sum_univ_succ,k,d,w,b,fluid,min_def]
  · norm_num [Fin.sum_univ_succ,w,d]
  · intro r x hx hs
    by_cases h : r.val = 0
    · rw [show r = 0 from Fin.ext h]
      exact HalfBudgetGap.long x
    exact HalfBudgetGap.short r h x hx hs

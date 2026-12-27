import AFTD.Prelude

/-!
# condorcet_clock_one_column_obstruction

Topic: social_choice   Node: e7e263891d51

Provenance: helper lemma. OP-4157, harvest IN-2926. IN-2832, experiments 80506 and 80511, state/campaigns/condorcet_four_tools/s2832/elect/README.md. Corrects the initialization for the single-root interpretation of condorcet_clock_switching_obstruction. This theorem concerns only the given scalar recurrence.

Start the binomial four-trial survival recursion at one column. Subtract from .50015 the product of .58⁴, .999999 raised to 16(K+1)+1, and the (K+1)-step survival divided by three. At constant rate 1/3 the score is below half for K≤109 but above half at K=118. For rates obtained by rounding p down to 1/3 or 2/5 at the threshold 2/5, it is below half through K=118 provided p lies in [1/3,1] and satisfies the stated adjacent calibration inequality.
-/

namespace ClockOneColumn
noncomputable section

set_option maxHeartbeats 1800000

def row (r : ℝ) (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  let x := (1-r)^j
  x^4*f 0 + 4*(1-x)*x^3*f 1 + 6*(1-x)^2*x^2*f 2 +
    4*(1-x)^3*x*f 3 + (1-x)^4*f 4

def alive (j : ℕ) : ℝ := if j = 0 then 0 else 1

def rate (x : ℝ) : ℝ := if 2/5 ≤ x then 2/5 else 1/3

def survive (p : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => alive
  | n+1 => row (rate (p n)) (survive p n)

def score (K : ℕ) (s : ℝ) : ℝ :=
  10003/20000 - (29/50 : ℝ)^4*(1-1/1000000)^(16*(K+1)+1)*s/3

def V (j : ℕ) : ℝ := if j = 0 then 0 else if j = 1 then 6546/10000 else
  if j = 2 then 8754/10000 else if j = 3 then 9615/10000 else 1

def mult (x : ℝ) : ℝ := if 2/5 ≤ x then 487/500 else 191/200

lemma start (j : ℕ) (hj : j ≤ 4) : 1 * V j ≤ alive j := by
  interval_cases j <;> norm_num [V,alive]

lemma advance (x c : ℝ) (hc : 0 ≤ c) (f : ℕ → ℝ) (ih : ∀ j ≤ 4, c * V j ≤ f j)
    (j : ℕ) (hj : j ≤ 4) : c * mult x * V j ≤ row (rate x) f j := by
  have a := ih 0 (by decide)
  have b := ih 1 (by decide)
  have u := ih 2 (by decide)
  have d := ih 3 (by decide)
  have e := ih 4 (by decide)
  norm_num [V] at a b u d e
  by_cases hh : 2/5 ≤ x <;>
    interval_cases j <;> norm_num [V,row,rate,mult,hh] <;> linarith only [a,b,u,d,e,hc]

lemma low (n j : ℕ) (hj : j ≤ 4) :
    (191/200 : ℝ)^n * V j ≤ (row (1/3))^[n] alive j := by
  induction n generalizing j with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero]
    exact start j hj
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have h := advance (1/3) ((191/200)^n) (by positivity) _ ih j hj
    rw [show rate (1/3) = 1/3 by norm_num [rate],
      show mult (1/3) = 191/200 by norm_num [mult]] at h
    exact h

lemma high (n j : ℕ) (hj : j ≤ 4) :
    (row (1/3))^[n+1] alive j ≤ (1911/2000 : ℝ)^n * (123/100) * V j := by
  induction n generalizing j with
  | zero =>
    rw [Function.iterate_one]
    interval_cases j <;> norm_num [row,alive,V]
  | succ n ih =>
    have a := ih 0 (by decide)
    have b := ih 1 (by decide)
    have c := ih 2 (by decide)
    have d := ih 3 (by decide)
    have e := ih 4 (by decide)
    have p : (0:ℝ) ≤ (1911/2000 : ℝ)^n := by positivity
    rw [Function.iterate_succ_apply', pow_succ]
    norm_num [V] at a b c d e
    interval_cases j <;> norm_num [row,V] <;> linarith only [a,b,c,d,e,p]

lemma sufficient (K : ℕ) (hk : K ≤ 118) (s : ℝ) (hs : 1/250 ≤ s) :
    score K s < 1/2 := by
  have keep : (998/1000 : ℝ) ≤ (1-1/1000000 : ℝ)^(16*(K+1)+1) := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1/1000000) by norm_num) (16*(K+1)+1)
    rw [← sub_eq_add_neg] at h
    apply le_trans _ h
    push_cast
    have k : (K:ℝ) ≤ 118 := by exact_mod_cast hk
    linarith only [k]
  unfold score
  have hs0 : 0 ≤ s := by linarith only [hs]
  have hk0 := le_trans (by norm_num : (0:ℝ) ≤ 998/1000) keep
  apply sub_lt_iff_lt_add.mpr
  calc
    (10003/20000 : ℝ) < 1/2 + (29/50:ℝ)^4*(998/1000)*(1/250)/3 := by norm_num
    _ ≤ _ := by gcongr

lemma failure : 1/2 < score 118 ((row (1/3))^[119] alive 1) := by
  have hs : (row (1/3))^[119] alive 1 ≤ 39/10000 :=
    (high 118 1 (by decide)).trans (by norm_num [V])
  have keep : (1-1/1000000 : ℝ)^(16*(118+1)+1 : ℕ) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hk : 0 ≤ (1-1/1000000 : ℝ)^(16*(118+1)+1 : ℕ) :=
    pow_nonneg (by norm_num) _
  unfold score
  apply lt_sub_iff_add_lt.mpr
  calc
    _ ≤ (1/2 : ℝ) + (29/50)^4*1*(39/10000)/3 := by
      exact add_le_add le_rfl (div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num) hk)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left keep (by norm_num))
            (by norm_num))) (by norm_num))
    _ < _ := by norm_num

lemma pair (x y : ℝ) (h :
    10003/20000 - 249/1000 + 249/3000*(1 + (1-x) + (1-x)^2 + (1-x)^3) ≤ y) :
    (191/200:ℝ)*(487/500) ≤ mult x * mult y := by
  by_cases hx : 2/5 ≤ x
  · by_cases hy : 2/5 ≤ y <;> norm_num [mult,hx,hy]
  · have t : (3/5:ℝ) ≤ 1-x := by linarith only [hx]
    have t2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/5) t 2
    have t3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/5) t 3
    have hy : 2/5 ≤ y := by linarith only [t,t2,t3,h]
    norm_num [mult,hx,hy]

lemma paired (p : ℕ → ℝ) (K : ℕ) (hk : K ≤ 118)
    (cal : ∀ i < K, 10003/20000 - 249/1000 +
      249/3000*(1 + (1-p i) + (1-p i)^2 + (1-p i)^3) ≤ p (i+1)) :
    1/250 ≤ survive p (K+1) 1 := by
  let q : ℝ := (191/200)*(487/500)
  have q0 : 0 ≤ q := by norm_num [q]
  have q1 : q ≤ 1 := by norm_num [q]
  have ev (m : ℕ) (hm : 2*m ≤ K+1) (j : ℕ) (hj : j ≤ 4) :
      q^m * V j ≤ survive p (2*m) j := by
    induction m generalizing j with
    | zero =>
      rw [pow_zero, Nat.mul_zero, survive]
      exact start j hj
    | succ m ih =>
      have first : ∀ k ≤ 4, q^m * mult (p (2*m)) * V k ≤ survive p (2*m+1) k := by
        intro k h
        rw [survive]
        exact advance _ _ (pow_nonneg q0 m) _ (ih (by omega)) k h
      have hm0 : 0 ≤ mult (p (2*m)) := by unfold mult; split <;> norm_num
      have second := advance (p (2*m+1)) _ (mul_nonneg (pow_nonneg q0 m) hm0)
        _ first j hj
      have hpair : q ≤ mult (p (2*m)) * mult (p (2*m+1)) :=
        pair _ _ (cal (2*m) (by omega))
      have hV : 0 ≤ V j := by interval_cases j <;> norm_num [V]
      rw [show 2*(m+1) = 2*m+1+1 by omega, survive, pow_succ]
      apply le_trans _ second
      rw [mul_assoc (q^m) (mult (p (2*m)))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpair (pow_nonneg q0 m)) hV
  let m := (K+1)/2
  have sm : m ≤ 59 := by dsimp [m]; omega
  have hq : q^59 ≤ q^m := pow_le_pow_of_le_one q0 q1 sm
  have lim : 2*m ≤ K+1 := by dsimp [m]; omega
  have vv : 0 ≤ V 1 := by norm_num [V]
  rcases (show K+1 = 2*m ∨ K+1 = 2*m+1 by dsimp [m]; omega) with he|ho
  · rw [he]
    exact le_trans (by norm_num [q,V] : (1/250:ℝ) ≤ q^59 * V 1)
      ((mul_le_mul_of_nonneg_right hq vv).trans (ev m lim 1 (by decide)))
  · have last := advance (p (2*m)) _ (pow_nonneg q0 m) _ (ev m lim) 1 (by decide)
    have mr : 191/200 ≤ mult (p (2*m)) := by unfold mult; split <;> norm_num
    rw [ho, survive]
    exact le_trans (by norm_num [q,V] : (1/250:ℝ) ≤ q^59 * (191/200) * V 1)
      ((mul_le_mul_of_nonneg_right (mul_le_mul hq mr (by norm_num) (pow_nonneg q0 m)) vv).trans last)

end
end ClockOneColumn

open ClockOneColumn
set_option maxHeartbeats 1800000

theorem condorcet_clock_one_column_obstruction :
    (∀ K : ℕ, K ≤ 109 → score K ((row (1/3))^[K+1] alive 1) < 1/2) ∧
    1/2 < score 118 ((row (1/3))^[119] alive 1) ∧
    ∀ (K : ℕ) (p : ℕ → ℝ), K ≤ 118 →
      (∀ i ≤ K, 1/3 ≤ p i ∧ p i ≤ 1) →
      (∀ i < K, 10003/20000 - 249/1000 +
        249/3000*(1 + (1-p i) + (1-p i)^2 + (1-p i)^3) ≤ p (i+1)) →
      score K (survive p (K+1) 1) < 1/2 := by
  refine ⟨?_, failure, ?_⟩
  · intro K hk
    apply sufficient K (by omega)
    have h : (191/200:ℝ)^110 ≤ (191/200:ℝ)^(K+1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact le_trans (by norm_num [ClockOneColumn.V] : (1/250:ℝ) ≤ (191/200:ℝ)^110 * ClockOneColumn.V 1)
      ((mul_le_mul_of_nonneg_right h (by norm_num [ClockOneColumn.V] : 0 ≤ ClockOneColumn.V 1)).trans
        (low (K+1) 1 (by decide)))
  · intro K p hk _hr cal
    exact sufficient K hk _ (paired p K hk cal)

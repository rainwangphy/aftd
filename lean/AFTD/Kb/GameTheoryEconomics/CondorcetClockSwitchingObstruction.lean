import AFTD.Prelude

/-!
# condorcet_clock_switching_obstruction

Topic: social_choice   Node: 0df8cb22ee9c

Provenance: helper lemma. OP-4157, IN-2832. A bound on the height-capped clock construction for condorcet_dimension_le_four. See state/campaigns/condorcet_four_tools/s2832/elect/README.md and experiments 80426, 80430.

Use the four-trial binomial transition with success probability 1−(2/3)^j from state j. For any height cap K through 118, subtract from .50015 the probability of four silent .42 seeds, no fresh continuation among 16(K+1)+1 gates at rate .000001, a marked root at rate 1/3 and survival from four for K+1 transitions. The remainder is strictly below half. This is the survival calculation for the sixteen-vertex layers, with no election claim.
-/

theorem condorcet_clock_switching_obstruction (K : ℕ) (small : K ≤ 118) :
    let T : (ℕ → ℝ) → ℕ → ℝ := fun f j =>
      let x := (2/3 : ℝ)^j
      x^4*f 0 + 4*(1-x)*x^3*f 1 + 6*(1-x)^2*x^2*f 2 +
        4*(1-x)^3*x*f 3 + (1-x)^4*f 4
    let alive : ℕ → ℝ := fun j => if j = 0 then 0 else 1
    10003/20000 - (29/50 : ℝ)^4*(1-1/1000000)^(16*(K+1)+1)*
      ((T^[K+1]) alive 4)/3 < 1/2 := by
  intro T alive
  let V : ℕ → ℝ := fun j => if j = 0 then 0 else if j = 1 then 6546/10000 else
    if j = 2 then 8754/10000 else if j = 3 then 9615/10000 else 1
  have bound (n j : ℕ) (hj : j ≤ 4) :
      (191/200 : ℝ)^n * V j ≤ (T^[n]) alive j := by
    induction n generalizing j with
    | zero =>
      rw [Function.iterate_zero_apply]
      interval_cases j <;> norm_num [alive, V]
    | succ n ih =>
      have a := ih 0 (by decide)
      have b := ih 1 (by decide)
      have c := ih 2 (by decide)
      have d := ih 3 (by decide)
      have e := ih 4 (by decide)
      have p : (0:ℝ) ≤ (191/200 : ℝ)^n := by positivity
      rw [Function.iterate_succ_apply', pow_succ]
      norm_num [V] at a b c d e
      interval_cases j <;> norm_num [T,V] <;> linarith only [a,b,c,d,e,p]
  have lb : (191/200 : ℝ)^119 ≤ (T^[K+1]) alive 4 := by
    have b := bound (K+1) 4 le_rfl
    norm_num [V] at b
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : K+1 ≤ 119)).trans b
  have keep : (998/1000 : ℝ) ≤ (1-1/1000000 : ℝ)^(16*(K+1)+1) := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1/1000000) by norm_num) (16*(K+1)+1)
    rw [← sub_eq_add_neg] at h
    apply le_trans _ h
    push_cast
    have k : (K:ℝ) ≤ 118 := by exact_mod_cast small
    linarith only [k]
  apply sub_lt_iff_lt_add.mpr
  calc
    (10003/20000 : ℝ) < 1/2 + (29/50:ℝ)^4*(998/1000)*(191/200:ℝ)^119/3 := by norm_num
    _ ≤ _ := by gcongr

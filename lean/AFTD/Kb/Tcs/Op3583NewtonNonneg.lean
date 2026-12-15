import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583DdStep
import AFTD.Kb.Tcs.Op3583Dd

/-!
# op3583_newton_nonneg

Topic: combinatorics   Node: 5edf14bbd881

Provenance: helper lemma. Helper for a sufficient condition for the sign in arXiv:2612.17520, equations (5) and (6), towards OP-3583.

If a signed linear combination of point evaluations is nonnegative on all Newton basis polynomials through degree p, it is nonnegative on every sequence with nonnegative initial divided differences.
-/

open Finset Filter Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem op3583_newton_nonneg (x : ℕ → ℝ) (p : ℕ)
    (hx : ∀ i j, i < j → j ≤ p → x i < x j)
    (w f : ℕ → ℝ)
    (hw : ∀ k ≤ p, 0 ≤ ∑ j ∈ range (p+1), w j * ∏ l ∈ range k, (x j - x l))
    (hf : ∀ n ≤ p, 0 ≤ op3583_dd x n 0 f) :
    0 ≤ ∑ j ∈ range (p+1), w j * f j := by
  let D := op3583_dd x
  have mulX (g : ℕ → ℝ) (a : ℝ) (n i : ℕ) (h : i+n+1 ≤ p) :
      D (n+1) i (fun j => (x j-a)*g j) =
        (x (i+n+1)-a)*D (n+1) i g + D n i g := by
    induction n generalizing i with
    | zero =>
      apply mul_right_cancel₀ (sub_pos.mpr (hx i (i+0+1) (by omega) h)).ne'
      rw [op3583_dd_step x p hx _ _ _ h,add_mul,mul_assoc,op3583_dd_step x p hx _ _ _ h]
      change (x (i+1)-a)*g (i+1)-(x i-a)*g i =
        (x (i+1)-a)*(g (i+1)-g i)+g i*(x (i+1)-x i)
      ring
    | succ n ih =>
      apply mul_right_cancel₀ (sub_pos.mpr (hx i (i+(n+1)+1) (by omega) h)).ne'
      rw [op3583_dd_step x p hx _ _ _ h, add_mul, mul_assoc, op3583_dd_step x p hx _ _ _ h,
        ih (i+1) (by omega),ih i (by omega),show i+1+n+1=i+(n+1)+1 by omega]
      linear_combination -(op3583_dd_step x p hx g i n (by omega))
  let P := fun (k j : ℕ) => ∏ l ∈ range k, (x j - x l)
  have one (n i : ℕ) (h : i+n+1 ≤ p) : D (n+1) i (P 0) = 0 := by
    induction n generalizing i with
    | zero =>
      apply mul_right_cancel₀ (sub_pos.mpr (hx i (i+0+1) (by omega) h)).ne'
      rw [op3583_dd_step x p hx _ _ _ h]
      simp [op3583_dd,P]
    | succ n ih =>
      apply mul_right_cancel₀ (sub_pos.mpr (hx i (i+(n+1)+1) (by omega) h)).ne'
      rw [op3583_dd_step x p hx _ _ _ h, ih (i+1) (by omega), ih i (by omega), sub_self,zero_mul]
  have delta (k n : ℕ) (h : n ≤ p) : D n 0 (P k) = if k=n then 1 else 0 := by
    induction k generalizing n with
    | zero =>
      cases n with
      | zero => simp [D,op3583_dd,P]
      | succ n => rw [one _ _ (by omega),if_neg (by omega)]
    | succ k ih =>
      rw [show P (k+1) = (fun j => (x j - x k)*P k j) by
        funext j; unfold P; rw [prod_range_succ,mul_comm]]
      cases n with
      | zero =>
        change (x 0-x k)*P k 0 = _
        change (x 0-x k)*D 0 0 (P k) = _
        rw [ih 0 (by omega),if_neg (show k+1 ≠ 0 by omega)]
        split <;> simp_all only [sub_self,mul_zero,zero_mul]
      | succ n =>
        rw [mulX _ _ n 0 (by omega),ih (n+1) h, ih n (by omega),zero_add]
        by_cases e : k=n+1
        · rw [e,sub_self,zero_mul,zero_add]
          simp
        · rw [if_neg e,mul_zero,zero_add]; simp
  let F : ℕ → ℝ := ∑ k ∈ range (p+1), D k 0 f • P k
  have base (n : ℕ) (h : n ≤ p) : D n 0 F = D n 0 f := by
    unfold F
    rw [map_sum]
    simp only [map_smul,smul_eq_mul,delta _ n h,mul_ite,mul_one,mul_zero]
    simp [show n < p+1 by omega]
  have eq (i n : ℕ) (h : i+n ≤ p) : D n i F = D n i f := by
    induction i generalizing n with
    | zero => exact base _ (by omega)
    | succ i ih =>
      have e := op3583_dd_step x p hx F i n (by omega)
      rw [ih (n+1) (by omega),ih n (by omega),op3583_dd_step x p hx _ _ _ (by omega)] at e
      exact (sub_left_inj.mp e).symm
  have hsum : (∑ j ∈ range (p+1), w j * f j) = ∑ j ∈ range (p+1), w j * F j := by
    apply sum_congr rfl
    intro i hi
    exact congrArg (w i * ·) (eq i 0 (by have := mem_range.mp hi; omega)).symm
  rw [hsum]
  simp only [F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  apply sum_nonneg
  intro k hk
  have hl : k ≤ p := by have := mem_range.mp hk; omega
  convert mul_nonneg (hf k hl) (hw k hl) using 1
  rw [mul_sum]
  apply sum_congr rfl
  intros
  dsimp only [P,D]
  ring

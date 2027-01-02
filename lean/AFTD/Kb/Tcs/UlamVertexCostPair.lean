import AFTD.Prelude
import AFTD.Kb.Tcs.UlamOneSidedJumpBound
import AFTD.Kb.Tcs.UlamCellPowerStep
import AFTD.Kb.Tcs.UlamFiniteCellPair
import AFTD.Kb.Tcs.UlamTraceFourth
import AFTD.Kb.Tcs.UlamCellSmoothing

/-!
# ulam_vertex_cost_pair

Topic: combinatorics   Node: 0ddc26714b39

Provenance: helper lemma. IN-3898, OP-4544. Helper toward ulam_three_regular_slices, reducing both comparisons in state/campaigns/ulam_anticode_conjecture/priority.md to the same endpoint inequality via ulam_one_sided_jump_bound. See state/campaigns/ulam_anticode_conjecture/one.md and compare arXiv:math/0703683 Theorem 1.14 and https://theoryofcomputing.org/articles/v012a004/ Theorem 2.4.

For integer p=k+2≥3 and two observations of a finite product of independent uniform hidden atoms with correlation at most 1−1/p in each coordinate, take unit interval functions f,g of the respective observations. Suppose each hidden record x has cost 0≤m(x)≤1, with |f(x)−f(y)|≤m(x)+m(y) whenever x and y differ in a single coordinate. For every 0<t≤1 the pth power of the product of the means is bounded by the expectation of fg plus B_p (1−log t)(t+E m). In particular for indicator f one may use the indicator of a vertex cover of all single-coordinate changes of membership.
-/

set_option maxHeartbeats 1200000
namespace UDrop2
open UDrop UFans Finset UPulse
open scoped BigOperators
noncomputable section
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
variable {f g : (ι → A) → ℝ}

lemma log_delta {m n : ℝ} (mp : 0 < m) (np : 0 < n) :
    (Real.sqrt n - Real.sqrt m)^2 ≤
      n * Real.log n - m * Real.log m - (1 + Real.log m) * (n - m) := by
  have sm := Real.sqrt_pos_of_pos mp
  have sn := Real.sqrt_pos_of_pos np
  have h := Real.log_le_sub_one_of_pos (div_pos sm sn)
  rw [Real.log_div sm.ne' sn.ne', Real.log_sqrt mp.le, Real.log_sqrt np.le] at h
  have he : n * (Real.sqrt m / Real.sqrt n) = Real.sqrt n * Real.sqrt m := by
    rw [← mul_div_assoc]
    apply (div_eq_iff sn.ne').mpr
    calc
      n * Real.sqrt m = (Real.sqrt n * Real.sqrt n) * Real.sqrt m := by
        rw [Real.mul_self_sqrt np.le]
      _ = Real.sqrt n * Real.sqrt m * Real.sqrt n := by ring
  have step := mul_le_mul_of_nonneg_left h np.le
  rw [mul_sub n (Real.sqrt m / Real.sqrt n), he, mul_one] at step
  rw [sub_sq, Real.sq_sqrt np.le, Real.sq_sqrt mp.le]
  nlinarith only [step]

lemma pair_cap {f m : (ι → A) → ℝ}
    (hm : ∀ x i a, |f x - f (Function.update x i a)| ≤ m x + m (Function.update x i a))
    (S : Finset ι) (i : ι) (hi : i ∉ S) (x : ι → A) :
    |jump f S i x| ≤ pin (insert i S) m x + pin S m x := by
  have e (a : A) (y : ι → A) :
      mix (insert i S) (Function.update x i a) y =
        Function.update (mix (insert i S) x y) i a := by
    funext j
    by_cases h : j = i
    · subst j; simp [mix]
    simp [mix, h]
  have h : |𝔼 a, (pin (insert i S) f x - pin (insert i S) f (Function.update x i a))| ≤
      𝔼 a, (pin (insert i S) m x + pin (insert i S) m (Function.update x i a)) := by
    refine (abs_expect_le _ _).trans (expect_le_expect fun a _ => ?_)
    unfold pin
    rw [← expect_sub_distrib, ← expect_add_distrib]
    refine (abs_expect_le _ _).trans (expect_le_expect fun y _ => ?_)
    simp only [e]
    exact hm _ _ _
  simpa only [jump, expect_sub_distrib, expect_add_distrib, Fintype.expect_const,
    pin_update hi] using h

def wealth (t x m : ℝ) := 4*m*x^2 + 32*m*(Real.log m - Real.log t)

lemma ws {t x y m n : ℝ} (mp : 0 < m) (np : 0 < n)
    (xp : 0 ≤ x) (xh : x ≤ 1) (yp : 0 ≤ y) (yh : y ≤ 1) (cap : |y-x| ≤ n+m) :
    wealth t x m + |y-x|^3 + (8*m*x)*(y-x) +
      (4*x^2+32*(1+Real.log m-Real.log t))*(n-m) ≤ wealth t y n := by
  have cub := mul_le_mul_of_nonneg_left cap (sq_nonneg (y-x))
  have e : 0 ≤ 32-2*(3*x+y)^2 := by
    nlinarith only [show 0 ≤ 3*x+y by linarith,show 3*x+y ≤ 4 by linarith]
  have pair (u v : ℝ) : 0 ≤ (u^2+v^2)*(y-x)^2 + 2*(u^2-v^2)*(3*x+y)*(y-x) + 32*(u-v)^2 := by
    linarith only [sq_nonneg (u*(y-x)+(3*x+y)*(u-v)),sq_nonneg (v*(y-x)+(3*x+y)*(u-v)),
      mul_nonneg e (sq_nonneg (u-v))]
  have db := pair (Real.sqrt n) (Real.sqrt m)
  rw [Real.sq_sqrt np.le, Real.sq_sqrt mp.le] at db
  rw [pow_succ (|y-x|) 2, sq_abs]
  unfold wealth
  linarith only [db,log_delta mp np,cub]

def ledger (t : ℝ) (f m : (ι → A) → ℝ) (S : Finset ι) :=
  𝔼 x, wealth t (pin S f x) (t + pin S m x)

lemma ledger_step {m : (ι → A) → ℝ}
    (hm : ∀ x i a, |f x - f (Function.update x i a)| ≤ m x + m (Function.update x i a))
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (mb : ∀ x, 0 ≤ m x ∧ m x ≤ 1) {t : ℝ} (tp : 0 < t)
    (S : Finset ι) (i : ι) (hi : i ∉ S) :
    ledger t f m S + (𝔼 x, |jump f S i x|^3) ≤ ledger t f m (insert i S) := by
  let z := fun x => wealth t (pin (insert i S) f x) (t + pin (insert i S) m x)
  have step (x : ι → A) : wealth t (pin S f x) (t + pin S m x) +
      (𝔼 a, |jump f S i (Function.update x i a)|^3) ≤ 𝔼 a, z (Function.update x i a) := by
    have j (l : (ι → A) → ℝ) (a : A) :
        pin (insert i S) l (Function.update x i a)-pin S l x = jump l S i (Function.update x i a) := by
      unfold jump
      rw [p_stable l hi]
    have av (l : (ι → A) → ℝ) : (𝔼 a, jump l S i (Function.update x i a)) = 0 := by
      simp only [jump,p_stable l hi,expect_sub_distrib,Fintype.expect_const,pin_update hi,sub_self]
    have h (a : A) : |pin (insert i S) f (Function.update x i a)-pin S f x| ≤
        t + pin (insert i S) m (Function.update x i a) + (t+pin S m x) := by
      rw [j]
      have b := pair_cap hm S i hi (Function.update x i a)
      rw [p_stable m hi] at b
      linarith only [tp,b]
    have w := Finset.expect_le_expect (s:=univ) fun a _ =>
      ws (t:=t) (add_pos_of_pos_of_nonneg tp (p_range mb S x).1)
        (add_pos_of_pos_of_nonneg tp (p_range mb (insert i S) (Function.update x i a)).1)
        (p_range hf S x).1 (p_range hf S x).2
        (p_range hf (insert i S) (Function.update x i a)).1
        (p_range hf (insert i S) (Function.update x i a)).2 (h a)
    simp only [add_sub_add_left_eq_sub,j,expect_add_distrib,← mul_expect,Fintype.expect_const,
      av,mul_zero,add_zero] at w
    exact w
  have res := Finset.expect_le_expect (s:=univ) fun x _ => step x
  rw [expect_add_distrib,avupd i z,avupd i (fun x => |jump f S i x|^3)] at res
  exact res

end
end UDrop2

open UDrop2 UDrop UFans Finset UPulse
open scoped BigOperators

theorem ulam_vertex_cost_pair (k : ℕ) (hk : 0 < k) :
    ∃ B : ℝ, 0 < B ∧
    ∀ {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
      {L R : ι → A → A → Prop} {ρ t : ℝ} {f g m : (ι → A) → ℝ},
      Gap L R ρ → 0 ≤ ρ → ((k:ℝ)+2)*ρ ≤ k+1 → Live L f → Live R g →
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
      (∀ x, 0 ≤ m x ∧ m x ≤ 1) →
      (∀ x i a, |f x - f (Function.update x i a)| ≤ m x + m (Function.update x i a)) →
      0 < t → t ≤ 1 →
      ((𝔼 x, f x)*(𝔼 x, g x))^(k+2) ≤ (𝔼 x, f x*g x) +
        B*(1-Real.log t)*(t + 𝔼 x, m x) := by
  obtain ⟨a,C,cp,cost⟩ := obtain_cost k hk
  refine ⟨36*C, by positivity, ?_⟩
  intro ι A fi di fa na L R ρ t f g m gap rp kr lf rg hf hg mb hm tp th
  have val (S : Finset ι) :
      pot k f g ∅ ≤ pot k f g S + C*ledger t f m S := by
    induction S using Finset.induction_on with
    | empty =>
      refine le_add_of_nonneg_right (mul_nonneg cp.le ?_)
      refine expect_nonneg fun x _ => ?_
      have v := (p_range mb ∅ x).1
      have w := sub_nonneg.mpr (Real.log_le_log tp (le_add_of_nonneg_right v))
      unfold wealth
      positivity
    | @insert i S hi ih =>
      have h := jump_step k cost gap rp lf rg hf hg kr hi
      have j := mul_le_mul_of_nonneg_left (ledger_step hm hf mb tp S i hi) cp.le
      linarith only [ih,h,j]
  have budget : ledger t f m univ ≤ 36*(1-Real.log t)*(t + 𝔼 x, m x) := by
    have p (x : ι → A) : wealth t (f x) (t+m x) ≤ 36*(1-Real.log t)*(t+m x) := by
      obtain ⟨mp,mq⟩ := mb x
      have fs : f x^2 ≤ 1 := pow_le_one₀ (hf x).1 (hf x).2
      have l := Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg tp mp)
      have r : 4*(f x)^2+32*(Real.log (t+m x) - Real.log t) ≤ 36*(1-Real.log t) := by
        linarith only [fs,l,th,mq,Real.log_le_sub_one_of_pos tp]
      unfold wealth
      linarith only [mul_le_mul_of_nonneg_right r (add_nonneg tp.le mp)]
    have b := Finset.expect_le_expect (s:=univ) fun x _ => p x
    rw [← mul_expect,expect_add_distrib,Fintype.expect_const] at b
    simpa only [ledger,pin_all] using b
  have base : pot k f g ∅ = ((𝔼 x, f x)*(𝔼 x, g x))^(k+2) := by
    simp only [pot,pin_none,Fintype.expect_const]
  have endp : pot k f g univ ≤ (𝔼 x, f x*g x) := by
    simp only [pot,pin_all]
    refine expect_le_expect fun x _ => ?_
    have b : 0 ≤ f x*g x := mul_nonneg (hf x).1 (hg x).1
    have u : f x*g x ≤ 1 := mul_le_one₀ (hf x).2 (hg x).1 (hg x).2
    simpa only [pow_one] using pow_le_pow_of_le_one b u (show 1 ≤ k+2 by omega)
  rw [← base]
  linarith only [val univ,mul_le_mul_of_nonneg_left budget cp.le,endp]

import AFTD.Prelude
import AFTD.Kb.Tcs.UlamOneSidedJumpBound
import AFTD.Kb.Tcs.UlamCellPowerStep
import AFTD.Kb.Tcs.UlamFiniteCellPair
import AFTD.Kb.Tcs.UlamTraceFourth
import AFTD.Kb.Tcs.UlamCellSmoothing

/-!
# ulam_max_derivative_pair

Topic: combinatorics   Node: b97d334a8097

Provenance: helper lemma. IN-3898, OP-4544. Application of ulam_one_sided_jump_bound to the derivative estimate in state/campaigns/ulam_anticode_conjecture/erasure.md, toward ulam_three_regular_slices and ulam_anticode_conjecture.

For each integer p=k+2≥3 there is B positive depending only on p. On a finite product of independent uniform atoms with coordinate observation relations of maximum correlation at most 1−1/p, let f and g be unit interval functions of the respective observations. Let m be a unit interval function on full records bounding for each i the absolute difference between f and f averaged in coordinate i. For 0<t≤1 with the mean of m at most t squared, the pth power of the product of the means of f and g is at most the expectation of fg plus B times t.
-/

set_option maxHeartbeats 2000000
namespace UDrop
open UFans Finset UPulse
open scoped BigOperators
noncomputable section
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
variable {L R : ι → A → A → Prop} {H ρ s : ℝ} {f g : (ι → A) → ℝ}


lemma jump_cap {f m : (ι → A) → ℝ}
    (hm : ∀ x i, |f x - 𝔼 a, f (Function.update x i a)| ≤ m x)
    (S : Finset ι) (i : ι) (hi : i ∉ S) (x : ι → A) :
    |jump f S i x| ≤ pin (insert i S) m x := by
  have e (a : A) (y : ι → A) :
      mix (insert i S) (Function.update x i a) y =
        Function.update (mix (insert i S) x y) i a := by
    funext j
    by_cases h : j = i
    · subst j; simp [mix]
    simp [mix,h]
  unfold jump
  rw [← pin_update hi f x]
  unfold pin
  rw [expect_comm, ← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le_expect fun y _ => ?_)
  simp only [e]
  exact hm _ _

def extra (t x m : ℝ) := t*m*x^2 + (t*x)^2 + m^2

lemma budget_step {t x y m n : ℝ} (tp : 0 ≤ t) (xp : 0 ≤ x) (xh : x ≤ 1) (ux : |y-x| ≤ n) :
    extra t x m + t*|y-x|^3 + (2*t*m*x+2*t^2*x)*(y-x)+(t*x^2+2*m)*(n-m) ≤
      extra t y n := by
  have h := mul_le_mul_of_nonneg_left ux (mul_nonneg tp (sq_nonneg (y-x)))
  have h' : 0 ≤ (t*(y-x)+x*(n-m))^2+(1-x^2)*(n-m)^2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ xp xh)) (sq_nonneg _))
  rw [pow_succ (|y-x|) 2, sq_abs]
  unfold extra
  linarith only [h,h']

def account (t : ℝ) (f m : (ι → A) → ℝ) (S : Finset ι) :=
  𝔼 x, extra t (pin S f x) (pin S m x)

lemma account_step {m : (ι → A) → ℝ} (hm : ∀ x i, |f x - 𝔼 a, f (Function.update x i a)| ≤ m x)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {t : ℝ} (tp : 0 ≤ t)
    (S : Finset ι) (i : ι) (hi : i ∉ S) :
    account t f m S + t*(𝔼 x, |jump f S i x|^3) ≤ account t f m (insert i S) := by
  let z := fun x => extra t (pin (insert i S) f x) (pin (insert i S) m x)
  have step (x : ι → A) : extra t (pin S f x) (pin S m x) +
      t*(𝔼 a, |jump f S i (Function.update x i a)|^3) ≤ 𝔼 a, z (Function.update x i a) := by
    have j (l : (ι → A) → ℝ) (a : A) :
        pin (insert i S) l (Function.update x i a)-pin S l x = jump l S i (Function.update x i a) := by
      unfold jump
      rw [p_stable l hi]
    have av (l : (ι → A) → ℝ) : (𝔼 a, jump l S i (Function.update x i a)) = 0 := by
      simp only [jump,p_stable l hi,expect_sub_distrib,Fintype.expect_const,pin_update hi,sub_self]
    have w := Finset.expect_le_expect (s:=univ) fun a _ =>
      budget_step (m:=pin S m x) (n:=pin (insert i S) m (Function.update x i a))
        (y:=pin (insert i S) f (Function.update x i a)) tp (p_range hf S x).1 (p_range hf S x).2
        (by rw [j]; exact jump_cap hm S i hi _)
    simp only [j,expect_add_distrib,← mul_expect,Fintype.expect_const,av,mul_zero,add_zero] at w
    exact w
  have res := Finset.expect_le_expect (s:=univ) fun x _ => step x
  rw [expect_add_distrib,← mul_expect,avupd i z,avupd i
    (fun x => |jump f S i x|^3)] at res
  exact res


end
end UDrop
open UFans Finset UPulse UDrop
open scoped BigOperators

theorem ulam_max_derivative_pair (k : ℕ) (hk : 0 < k) :
    ∃ B : ℝ, 0 < B ∧
    ∀ {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
      {L R : ι → A → A → Prop} {ρ t : ℝ} {f g m : (ι → A) → ℝ},
      Gap L R ρ → 0 ≤ ρ → ((k:ℝ)+2)*ρ ≤ k+1 → Live L f → Live R g →
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
      (∀ x, 0 ≤ m x ∧ m x ≤ 1) → (∀ x i, |f x - 𝔼 a, f (Function.update x i a)| ≤ m x) →
      0 < t → t ≤ 1 → (𝔼 x, m x) ≤ t^2 →
      ((𝔼 x, f x)*(𝔼 x, g x))^(k+2) ≤ (𝔼 x, f x * g x) + B*t := by
  obtain ⟨a,C,cp,cost⟩ := obtain_cost k hk
  refine ⟨3*C,by positivity,?_⟩
  intro ι A fi di fa na L R ρ t f g m gap rp kr lf rg hf hg mb hm tp th mt
  have val (S : Finset ι) :
      t*pot k f g ∅ ≤ t*pot k f g S + C*account t f m S := by
    induction S using Finset.induction_on with
    | empty =>
      refine le_add_of_nonneg_right (mul_nonneg cp.le ?_)
      refine expect_nonneg fun x _ => ?_
      have v := (p_range mb ∅ x).1
      unfold extra
      positivity
    | @insert i S hi ih =>
      have h := mul_le_mul_of_nonneg_left (jump_step k cost gap rp lf rg hf hg kr hi) tp.le
      have j := mul_le_mul_of_nonneg_left (account_step hm hf tp.le S i hi) cp.le
      linarith only [ih,h,j]
  have budget : account t f m univ ≤ 3*t^2 := by
    have p (x : ι → A) : extra t (f x) (m x) ≤ 2*m x+t^2 := by
      obtain ⟨mp,mq⟩ := mb x
      have fs : f x^2 ≤ 1 := pow_le_one₀ (hf x).1 (hf x).2
      have a := (mul_le_of_le_one_right (mul_nonneg tp.le mp) fs).trans
        (mul_le_of_le_one_left mp th)
      have b := mul_le_of_le_one_right (sq_nonneg t) fs
      unfold extra
      linarith only [a,b,mul_le_of_le_one_right mp mq]
    have h := Finset.expect_le_expect (s:=univ) fun x _ => p x
    rw [expect_add_distrib,← mul_expect,Fintype.expect_const] at h
    simp only [account,pin_all]
    linarith only [mt,h]
  have base : pot k f g ∅ = ((𝔼 x, f x)*(𝔼 x, g x))^(k+2) := by
    simp only [pot,pin_none,Fintype.expect_const]
  have endp : pot k f g univ ≤ (𝔼 x, f x*g x) := by
    simp only [pot,pin_all]
    refine expect_le_expect fun x _ => ?_
    have b : 0 ≤ f x*g x := mul_nonneg (hf x).1 (hg x).1
    have u : f x*g x ≤ 1 := mul_le_one₀ (hf x).2 (hg x).1 (hg x).2
    simpa only [pow_one] using pow_le_pow_of_le_one b u (show 1 ≤ k+2 by omega)
  rw [← base]
  apply le_of_mul_le_mul_left _ tp
  linarith only [val univ,mul_le_mul_of_nonneg_left budget cp.le,
    mul_le_mul_of_nonneg_left endp tp.le]

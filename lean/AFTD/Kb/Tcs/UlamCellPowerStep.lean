import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTraceFourth
import AFTD.Kb.Tcs.UlamCellSmoothing

/-!
# ulam_cell_power_step

Topic: combinatorics   Node: a5d9ce59f988

Provenance: helper lemma. IN-3898, OP-4544. Helper for ulam_uniform_order_pair, toward ulam_anticode_conjecture (arXiv:2403.02276 Conjecture 1, arXiv:2612.40620 Section 6). See state/campaigns/ulam_anticode_conjecture/product.md. Compare the finite product conclusion of arXiv:math/0703683 Theorem 1.14 and Proposition 1.15, and the discrete induction of https://theoryofcomputing.org/articles/v012a004/ Section 2.

For two functions in the unit interval respecting coordinate relations with maximal correlation at most ρ, reveal a new coordinate i after a set S. For p=k+2 with pρ≤p−1 use the mean of the pth power of the product of the two conditional means as potential. The drop in potential is at most 16p³ times each of two quantities, the sum of the third absolute moments of the increments and the mean of the absolute product of the increments.
-/

set_option maxHeartbeats 1800000
namespace UPulse
open UFans Finset
open scoped BigOperators
noncomputable section
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]

variable {L R : ι → A → A → Prop} {H ρ s : ℝ} {f g : (ι → A) → ℝ}

def loss (k : ℕ) : ℝ := 16 * ((k:ℝ)+2)^3

private lemma pexp {x y : ℝ} (xp : 0 ≤ x) (xh : x ≤ 1) (yp : 0 ≤ y) (yh : y ≤ 1)
    (k : ℕ) :
    x^(k+2) + (k+2:ℝ)*x^(k+1)*(y-x) + ((k+2:ℝ)*(k+1)/2)*x^k*(y-x)^2 -
      ((k+2:ℝ)^3)*|y-x|^3 ≤ y^(k+2) := by
  induction k with
  | zero =>
    have t := pow_nonneg (abs_nonneg (y-x)) 3
    norm_num
    linarith only [t]
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_left ih yp
    have u : ((k+2:ℝ)*(k+1)/2)*x^k*(y-x)^3 ≥ -(((k+2:ℝ)*(k+1)/2)*|y-x|^3) := by
      have z : -(x^k*|y-x|^3) ≤ x^k*(y-x)^3 := by
        rw [← mul_neg,← abs_pow]
        exact mul_le_mul_of_nonneg_left (neg_abs_le _) (pow_nonneg xp _)
      have v := mul_le_of_le_one_left (pow_nonneg (abs_nonneg (y-x)) 3)
        (show x^k ≤ 1 from pow_le_one₀ xp xh)
      have r := mul_le_mul_of_nonneg_left (le_trans (neg_le_neg v) z)
        (show 0 ≤ (k+2:ℝ)*(k+1)/2 by positivity)
      rw [mul_neg,← mul_assoc] at r
      exact r
    have w := mul_le_of_le_one_left
      (show 0 ≤ ((k+2:ℝ)^3)*|y-x|^3 by positivity) yh
    have z : ((k+2:ℝ)^3+(k+2)*(k+1)/2) * |y-x|^3 ≤ (k+1+2:ℝ)^3 * |y-x|^3 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith only [sq_nonneg (k:ℝ),Nat.cast_nonneg (α:=ℝ) k]
    push_cast
    simp only [pow_succ] at h ⊢
    linarith only [h,u,w,z]

lemma lower_quad {x y u v : ℝ}
    (xp : 0 ≤ x) (xh : x ≤ 1) (yp : 0 ≤ y) (yh : y ≤ 1)
    (up : 0 ≤ x+u) (uh : x+u ≤ 1) (vp : 0 ≤ y+v) (vh : y+v ≤ 1) (k : ℕ) :
    (x*y)^(k+2) + ((k:ℝ)+2)*(x*y)^(k+1)*(y*u+x*v) +
      (((k:ℝ)+2)/2)*(x*y)^k *
       (((k:ℝ)+1)*((y*u)^2+(x*v)^2) + 2*(k+2)*(y*u)*(x*v)) -
      loss k * (|u|^3+|v|^3) ≤ ((x+u)*(y+v))^(k+2) := by
  let z := x*y
  let t := (x+u)*(y+v)-z
  let b := y*u+x*v
  let w := |u|^3+|v|^3
  have zp := mul_nonneg xp yp
  have zh : x*y ≤ 1 := mul_le_one₀ xh yp yh
  have h := pexp zp zh (mul_nonneg up vp) (mul_le_one₀ uh vp vh) k
  have lim : (|u|+|v|)^3 ≤ 4*w := by
    have e := mul_nonneg (add_nonneg (abs_nonneg u) (abs_nonneg v)) (sq_nonneg (|u|-|v|))
    unfold w
    linarith only [e]
  have step (a d : ℝ) (ap : 0 ≤ a) (ah : a ≤ 1) : |a*d| ≤ |d| := by
    rw [abs_mul,abs_of_nonneg ap]; exact mul_le_of_le_one_left (abs_nonneg _) ah
  have tlim : |t| ≤ |u|+|v| := by
    rw [show t = (y+v)*u+x*v by unfold t z; ring]
    exact (abs_add_le _ _).trans (add_le_add (step _ _ vp vh) (step _ _ xp xh))
  have blim : |b| ≤ |u|+|v| :=
    (abs_add_le _ _).trans (add_le_add (step _ _ yp yh) (step _ _ xp xh))
  have tl : |t|^3 ≤ 4*w := (pow_le_pow_left₀ (abs_nonneg _) tlim 3).trans lim
  have dl : b^2-t^2 ≤ 8*w := by
    rw [sq_sub_sq,show b-t= -(u*v) by unfold b t z; ring]
    apply le_trans (le_abs_self _)
    simp only [abs_mul,abs_neg]
    have e : |b+t| ≤ 2*(|u|+|v|) := (abs_add_le _ _).trans (by linarith only [tlim,blim])
    have s : |u| * |v| ≤ (|u|+|v|)^2 := by linarith only [sq_nonneg (|u|-|v|),sq_nonneg (|u|+|v|)]
    have m := mul_le_mul s e (abs_nonneg _) (sq_nonneg _)
    linarith only [m,lim]
  have c : ((k:ℝ)+2)*((k:ℝ)+1)/2*z^k ≤ (k+2:ℝ)^3 := by
    refine le_trans (mul_le_of_le_one_right (by positivity) (show z^k ≤ 1 from pow_le_one₀ zp zh)) ?_
    nlinarith [show 0 ≤ (k:ℝ)^3 by positivity]
  have ql := mul_le_mul dl c (show 0 ≤ ((k:ℝ)+2)*((k:ℝ)+1)/2*z^k by unfold z; positivity)
    (show 0 ≤ (8:ℝ)*w by unfold w; positivity)
  have ol := mul_le_mul_of_nonneg_left tl (show 0 ≤ ((k:ℝ)+2)^3 by positivity)
  have wl := mul_nonneg (show 0 ≤ ((k:ℝ)+2)^3 by positivity) (show 0 ≤ w by unfold w; positivity)
  change z^(k+2) + (k+2:ℝ)*z^(k+1)*t + _*z^k*t^2 -
      ((k+2:ℝ)^3)*|t|^3 ≤ _ at h
  have lin : z^(k+2) + (k+2:ℝ)*z^(k+1)*t + (k+2:ℝ)*(k+1)/2*z^k*b^2 -
      16*(k+2:ℝ)^3*w ≤ ((x+u)*(y+v))^(k+2) := by
    linarith only [h,ql,ol,wl]
  unfold t b w at lin
  unfold z at lin
  unfold loss
  convert lin using 1
  simp only [pow_succ]
  ring

private lemma pow_lip {x y : ℝ} (xp : 0 ≤ x) (xh : x ≤ 1) (yp : 0 ≤ y) (yh : y ≤ 1)
    (n : ℕ) : |x^n-y^n| ≤ n * |x-y| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have id : x^(n+1)-y^(n+1) = x^n*(x-y) + y*(x^n-y^n) := by ring
    rw [id,Nat.cast_succ]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul,abs_mul, abs_of_nonneg (pow_nonneg xp n),abs_of_nonneg yp]
    have e := mul_le_of_le_one_left (abs_nonneg (x-y)) (show x^n ≤ 1 from pow_le_one₀ xp xh)
    have h := mul_le_of_le_one_left (abs_nonneg (x^n-y^n)) yh
    linarith only [ih,e,h]

lemma lower_sep {x y u v : ℝ}
    (xp : 0 ≤ x) (xh : x ≤ 1) (yp : 0 ≤ y) (yh : y ≤ 1)
    (up : 0 ≤ x+u) (uh : x+u ≤ 1) (vp : 0 ≤ y+v) (vh : y+v ≤ 1) (k : ℕ) :
    (x*y)^(k+2) + ((k:ℝ)+2)*(x*y)^(k+1)*(y*u+x*v) -
      loss k * (|u| * |v|) ≤ ((x+u)*(y+v))^(k+2) := by
  have a := pow_lip up uh xp xh (k+2)
  have b := pow_lip vp vh yp yh (k+2)
  rw [add_sub_cancel_left] at a b
  have ab := mul_le_mul a b (abs_nonneg _) (by positivity)
  push_cast at ab
  have cost : ((k:ℝ)+2)^2 ≤ loss k := by
    unfold loss
    nlinarith [show 0 ≤ (k:ℝ)^3 by positivity]
  have l := mul_le_mul_of_nonneg_right cost (mul_nonneg (abs_nonneg u) (abs_nonneg v))
  rw [← abs_mul] at ab
  have cross := neg_le_abs (( (x+u)^(k+2)-x^(k+2))*((y+v)^(k+2)-y^(k+2)))
  have line (z w : ℝ) (hz : 0 ≤ z) (hw : 0 ≤ z+w) :
      z^(k+2)+((k:ℝ)+2)*z^(k+1)*w ≤ (z+w)^(k+2) := by
    have h (m : ℕ) : z^(m+1)+((m:ℝ)+1)*z^m*w ≤ (z+w)^(m+1) := by
      induction m with
      | zero => simp
      | succ m ih =>
        have t := mul_le_mul_of_nonneg_right ih hw
        have o := mul_nonneg (show 0 ≤ ((m:ℝ)+1)*z^m by positivity) (sq_nonneg w)
        push_cast
        simp only [pow_succ] at t ⊢
        linarith only [t,o]
    simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using h (k+1)
  have c := mul_le_mul_of_nonneg_right (line _ _ xp up) (pow_nonneg yp (k+2))
  have d := mul_le_mul_of_nonneg_left (line _ _ yp vp) (pow_nonneg xp (k+2))
  rw [mul_pow,mul_pow,mul_pow]
  simp only [pow_succ] at c d ab cross ⊢
  linarith only [c,d,ab,cross,l]

lemma loss_pos (k : ℕ) : 0 < loss k := by unfold loss; positivity

lemma p_quad {x y : ℝ} (k : ℕ) (kr : ((k:ℝ)+2)*ρ ≤ k+1) (rp : 0 ≤ ρ)
    (_xp : 0 ≤ x) (_yp : 0 ≤ y) (u v : A → ℝ)
    (h : (𝔼 a, u a * v a)^2 ≤ ρ^2 * (𝔼 a, u a ^ 2) * (𝔼 a, v a ^ 2)) :
    0 ≤ 𝔼 a, (((k:ℝ)+1)*((y*u a)^2+(x*v a)^2) + 2*(k+2)*(y*u a)*(x*v a)) := by
  let U := 𝔼 a, u a ^ 2
  let V := 𝔼 a, v a ^ 2
  let W := 𝔼 a, u a * v a
  have up : 0 ≤ U := expect_nonneg fun _ _ => sq_nonneg _
  have vp : 0 ≤ V := expect_nonneg fun _ _ => sq_nonneg _
  have cs : -(2*(y*x)*W) ≤ ρ*(y^2*U + x^2*V) := by
    change W^2 ≤ ρ^2 * U * V at h
    have q := mul_le_mul_of_nonneg_left h (sq_nonneg (2*(y*x)))
    have d := mul_nonneg (sq_nonneg ρ) (sq_nonneg (y^2*U - x^2*V))
    have w : (-(2*(y*x)*W))^2 ≤ (ρ*(y^2*U + x^2*V))^2 := by linarith only [q,d]
    exact le_of_sq_le_sq w (by positivity)
  have m := mul_le_mul_of_nonneg_left cs (show (0:ℝ) ≤ k+2 by positivity)
  have n := mul_le_mul_of_nonneg_right kr (show 0 ≤ y^2*U+x^2*V by positivity)
  have id (a) : 2*(k+2:ℝ)*(y*u a)*(x*v a) = 2*(k+2:ℝ)*(y*x)*(u a*v a) := by ring
  simp only [id,mul_pow, expect_add_distrib,← mul_expect]
  change 0 ≤ (k+1:ℝ)*(y^2*U + x^2*V) + 2*(k+2:ℝ)*(y*x)*W
  linarith only [m,n]

lemma means_lower {x y : ℝ} (k : ℕ) (kr : ((k:ℝ)+2)*ρ ≤ k+1) (rp : 0 ≤ ρ)
    (xp : 0 ≤ x) (xh : x ≤ 1) (yp : 0 ≤ y) (yh : y ≤ 1)
    (u v : A → ℝ) (hu : (𝔼 a, u a) = 0) (hv : (𝔼 a, v a) = 0)
    (ub : ∀ a, 0 ≤ x+u a ∧ x+u a ≤ 1) (vb : ∀ a, 0 ≤ y+v a ∧ y+v a ≤ 1)
    (h : (𝔼 a, u a * v a)^2 ≤ ρ^2 * (𝔼 a, u a ^ 2) * (𝔼 a, v a ^ 2)) :
    (x*y)^(k+2) ≤ (𝔼 a, ((x+u a)*(y+v a))^(k+2)) +
      loss k * (𝔼 a, (|u a|^3+|v a|^3)) ∧
    (x*y)^(k+2) ≤ (𝔼 a, ((x+u a)*(y+v a))^(k+2)) +
      loss k * (𝔼 a, |u a| * |v a|) := by
  have t : (𝔼 a : A, ((x*y)^(k+2) + ((k:ℝ)+2)*(x*y)^(k+1)*(y*u a+x*v a))) = (x*y)^(k+2) := by
    simp only [expect_add_distrib, ← mul_expect,Fintype.expect_const,hu,hv,mul_zero,add_zero]
  constructor
  · have w := Finset.expect_le_expect (s:=univ) fun a _ =>
      lower_quad xp xh yp yh (ub a).1 (ub a).2 (vb a).1 (vb a).2 k
    rw [expect_sub_distrib, expect_add_distrib,t,← mul_expect,← mul_expect] at w
    have d := mul_nonneg (show 0 ≤ ((k:ℝ)+2)/2*(x*y)^k by positivity)
      (p_quad k kr rp xp yp u v h)
    linarith only [w,d]
  have w := Finset.expect_le_expect (s:=univ) fun a _ =>
    lower_sep xp xh yp yh (ub a).1 (ub a).2 (vb a).1 (vb a).2 k
  rw [expect_sub_distrib,t,← mul_expect] at w
  linarith only [w]

lemma p_range (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (S : Finset ι) (x : ι → A) :
    0 ≤ pin S f x ∧ pin S f x ≤ 1 := by
  refine ⟨expect_nonneg (fun _ _ => (hf _).1),?_⟩
  calc
    _ ≤ 𝔼 _ : ι → A, (1:ℝ) := expect_le_expect fun _ _ => (hf _).2
    _ = _ := Fintype.expect_const _

lemma p_stable (f : (ι → A) → ℝ) {S : Finset ι} {i : ι} (hi : i ∉ S)
    (x : ι → A) (a : A) : pin S f (Function.update x i a) = pin S f x := by
  unfold pin
  refine expect_congr rfl fun y _ => ?_
  congr 1
  funext j
  by_cases h : j=i
  · subst j; simp [mix,hi]
  simp [mix,h]

lemma jump_live (lf : Live L f) (S : Finset ι) (i : ι) : Live L (jump f S i) := by
  intro j x a b h
  unfold jump
  rw [lf.pin _ j x a b h,lf.pin _ j x a b h]

def pot (k : ℕ) (f g : (ι → A) → ℝ) (S : Finset ι) :=
  𝔼 x, (pin S f x*pin S g x)^(k+2)

end
end UPulse
open UFans Finset UPulse
open scoped BigOperators

theorem ulam_cell_power_step {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
    {L R : ι → A → A → Prop} {ρ : ℝ} {f g : (ι → A) → ℝ}
    (gap : Gap L R ρ) (rp : 0 ≤ ρ) (lf : Live L f) (rg : Live R g)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (k : ℕ) (kr : ((k:ℝ)+2)*ρ ≤ k+1) {S : Finset ι} {i : ι} (hi : i ∉ S) :
    pot k f g S ≤ pot k f g (insert i S) +
      loss k * (𝔼 x, (|jump f S i x|^3+|jump g S i x|^3)) ∧
    pot k f g S ≤ pot k f g (insert i S) +
      loss k * (𝔼 x, |jump f S i x| * |jump g S i x|) := by
  let z := fun x => (pin (insert i S) f x*pin (insert i S) g x)^(k+2)
  have step (x : ι → A) :
      (pin S f x*pin S g x)^(k+2) ≤ (𝔼 a, z (Function.update x i a)) +
        loss k * (𝔼 a, (|jump f S i (Function.update x i a)|^3+|jump g S i (Function.update x i a)|^3)) ∧
      (pin S f x*pin S g x)^(k+2) ≤ (𝔼 a, z (Function.update x i a)) +
        loss k * (𝔼 a, |jump f S i (Function.update x i a)| * |jump g S i (Function.update x i a)|) := by
    have t (l : (ι → A) → ℝ) (a : A) :
        pin S l x + jump l S i (Function.update x i a) = pin (insert i S) l (Function.update x i a) := by
      unfold jump
      rw [p_stable l hi]; ring
    have m (l : (ι → A) → ℝ) :
        (𝔼 a, jump l S i (Function.update x i a)) = 0 := by
      simp only [jump,p_stable l hi,expect_sub_distrib,Fintype.expect_const,pin_update hi,sub_self]
    obtain ⟨f0,f1⟩ := p_range hf S x
    obtain ⟨g0,g1⟩ := p_range hg S x
    have t1 := means_lower k kr rp f0 f1 g0 g1 _ _ (m f) (m g)
      (fun a => by rw [t]; exact p_range hf _ _) (fun a => by rw [t]; exact p_range hg _ _)
      (gap i _ _ (jump_live lf S i i x) (jump_live rg S i i x) (m f) (m g))
    simpa only [t] using t1
  have t1 := Finset.expect_le_expect (s:=univ) fun x _ => (step x).1
  have t2 := Finset.expect_le_expect (s:=univ) fun x _ => (step x).2
  rw [expect_add_distrib,← mul_expect,avupd i z,avupd i
    (fun x => |jump f S i x|^3+|jump g S i x|^3)] at t1
  rw [expect_add_distrib,← mul_expect,avupd i z,avupd i
    (fun x => |jump f S i x| * |jump g S i x|)] at t2
  exact ⟨t1,t2⟩

import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTraceFourth
import AFTD.Kb.Tcs.UlamCellSmoothing
import AFTD.Kb.Tcs.UlamCellPowerStep

/-!
# ulam_cell_jump_charge

Topic: combinatorics   Node: 346f377c4438

Provenance: helper lemma. IN-3898, OP-4544. Helper for ulam_uniform_order_pair, toward ulam_anticode_conjecture (arXiv:2403.02276 Conjecture 1, arXiv:2612.40620 Section 6). See state/campaigns/ulam_anticode_conjecture/product.md. Compare the finite product conclusion of arXiv:math/0703683 Theorem 1.14 and Proposition 1.15, and the discrete induction of https://theoryofcomputing.org/articles/v012a004/ Section 2.

Let p=k+2, pρ≤p−1. Under the finite coordinate correlation bound ρ, the pointwise squared evaluation bound H on both classes and 0<a≤1, expose an additional coordinate of two functions valued in the unit interval. If the lesser of their two increment variances is at most a⁴/(144H)^r, the expected pth power of the product of the two conditional means plus 16p³ times the two budgets cannot decrease. Each budget is 17a times the conditional mean second moment plus four times the corresponding second moment for the residual above degree r.
-/

set_option maxHeartbeats 1800000
namespace UPulse
open UFans Finset
open scoped BigOperators
noncomputable section
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]

variable {L R : ι → A → A → Prop} {H ρ s : ℝ} {f g : (ι → A) → ℝ}

lemma fr_pin_sq (lf : Live L f) (atL : Atom L H) (hH : 1 ≤ H)
    (S : Finset ι) (x : ι → A) :
    pin S (fun y => f y ^ 2) x ≤ H ^ S.card * (𝔼 y, f y ^ 2) := by
  induction S using Finset.induction_on with
  | empty =>
    have em (y : ι → A) : mix ∅ x y = y := by funext j; simp [mix]
    simp only [pin, em, card_empty, pow_zero, one_mul, le_refl]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi, pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (zero_le_one.trans hH))
    rw [← pin_update hi (fun y => f y ^ 2) x]
    unfold pin
    rw [expect_comm, mul_expect]
    refine expect_le_expect fun y _ => ?_
    have upd (a : A) :
        mix (insert i S) (Function.update x i a) y =
          Function.update (mix (insert i S) x y) i a := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [mix]
      simp [mix, hj]
    simp_rw [upd]
    let z := mix (insert i S) x y
    simpa only [Function.update_eq_self] using
      atL i (fun a => f (Function.update z i a)) (lf i z) (z i)

lemma fr_coord_sq (lf : Live L f) (atL : Atom L H) (hH : 1 ≤ H)
    (S : Finset ι) (x : ι → A) :
    (Coord f S x)^2 ≤ H ^ S.card * (𝔼 y, (Coord f S y)^2) := by
  simpa only [pin, (clean f S).1, Fintype.expect_const] using
    fr_pin_sq (lf.coord S) atL hH S x

lemma low_fourth (lf : Live L f) (atL : Atom L H) (hH : 1 ≤ H) (r : ℕ) :
    (𝔼 x, (Low r f x)^4) ≤ (144*H)^r * (𝔼 x, (Low r f x)^2)^2 := by
  let D := (univ : Finset (Finset ι)).filter (fun S => S.card ≤ r)
  let G := fun x => ∑ S ∈ D, (Coord f S x)^2
  let M : ℝ := 𝔼 x, (Low r f x)^2
  have mean : (𝔼 x, G x) = M := by
    unfold G
    rw [expect_sum_comm]
    exact (orthsum (Coord f) (clean f) D).symm
  have cap (x : ι → A) : G x ≤ H ^ r * M := by
    rw [← mean]
    unfold G
    rw [expect_sum_comm, mul_sum]
    refine sum_le_sum fun S hS => ?_
    exact (fr_coord_sq lf atL hH S x).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH (mem_filter.mp hS).2)
        (expect_nonneg fun _ _ => sq_nonneg _))
  have bound : (𝔼 x, (G x)^2) ≤ H ^ r * M * M := by
    calc
      _ ≤ 𝔼 x, H ^ r * M * G x := by
        refine expect_le_expect fun x _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (cap x) (sum_nonneg fun _ _ => sq_nonneg _)
      _ = _ := by rw [← mul_expect, mean]
  calc
    _ ≤ (144 : ℝ)^r * (𝔼 x, (G x)^2) := fourth_compare r f
    _ ≤ (144 : ℝ)^r * (H ^ r * M * M) :=
      mul_le_mul_of_nonneg_left bound (by positivity)
    _ = (144 * H)^r * M^2 := by rw [mul_pow]; ring


private lemma sp_pin_comm (f : (ι → A) → ℝ) (S T : Finset ι) (x : ι → A) :
    (𝔼 y, 𝔼 z, f (mix T (mix S x y) z)) = 𝔼 y, 𝔼 z, f (mix S (mix T x y) z) := by
  change pin S (pin T f) x = pin T (pin S f) x
  rw [pin_pin, pin_pin, inter_comm]

private lemma sp_coord_pin (f : (ι → A) → ℝ) (S T : Finset ι) (x : ι → A) :
    Coord (pin S f) T x = pin S (Coord f T) x := by
  unfold Coord pin
  rw [expect_sum_comm]
  refine sum_congr rfl fun U _ => ?_
  rw [← mul_expect]
  exact congrArg (fun z => (-1 : ℝ) ^ (T.card - U.card) * z) (sp_pin_comm f U S x)

private lemma sp_coord_sub (f g : (ι → A) → ℝ) (T : Finset ι) (x : ι → A) :
    Coord (fun y => f y - g y) T x = Coord f T x - Coord g T x := by
  simp only [Coord, pin, expect_sub_distrib, mul_sub, sum_sub_distrib]

lemma sp_coord_jump (f : (ι → A) → ℝ) (S : Finset ι) (i : ι) (T : Finset ι) (x : ι → A) :
    Coord (jump f S i) T x =
      pin (insert i S) (Coord f T) x - pin S (Coord f T) x := by
  change Coord (fun y => pin (insert i S) f y - pin S f y) T x = _
  rw [sp_coord_sub, sp_coord_pin, sp_coord_pin]

lemma jump_low (f : (ι → A) → ℝ) (S : Finset ι) (i : ι) (r : ℕ) :
    Low r (jump f S i) = jump (Low r f) S i := by
  funext x
  have aux (W : Finset ι) : pin W (Low r f) x =
      ∑ T ∈ (univ : Finset (Finset ι)).filter (fun T => T.card ≤ r),
        pin W (Coord f T) x := by
    unfold pin Low
    rw [expect_sum_comm]
  change Low r (jump f S i) x = pin (insert i S) (Low r f) x - pin S (Low r f) x
  rw [aux, aux, ← sum_sub_distrib]
  exact sum_congr rfl fun T _ => sp_coord_jump f S i T x

-- Precisely the newly revealed supports contribute to this difference.
lemma sp_jump_formula (f : (ι → A) → ℝ) (S : Finset ι) (i : ι) (T : Finset ι) (x : ι → A) :
    Coord (jump f S i) T x =
      if T ⊆ insert i S ∧ ¬ T ⊆ S then Coord f T x else 0 := by
  rw [sp_coord_jump, pin_clean (clean f T), pin_clean (clean f T)]
  by_cases h : T ⊆ S
  · have ht : T ⊆ insert i S := h.trans (subset_insert i S)
    simp [h, ht]
  simp [h]

private lemma sp_nonneg (f : (ι → A) → ℝ) (T : Finset ι) : 0 ≤ en f T :=
  expect_nonneg fun _ _ => sq_nonneg _

private lemma sp_jump_en (f : (ι → A) → ℝ) (S : Finset ι) (i : ι) (T : Finset ι) :
    en (jump f S i) T ≤ if i ∈ T then en f T else 0 := by
  by_cases h : T ⊆ insert i S ∧ ¬ T ⊆ S
  · have hi : i ∈ T := by
      by_contra hn
      apply h.2
      intro j hj
      exact (mem_insert.mp (h.1 hj)).resolve_left (fun e => hn (e ▸ hj))
    simp only [en, sp_jump_formula, if_pos h, if_pos hi, le_refl]
  have z : en (jump f S i) T = 0 := by
    unfold en
    refine expect_eq_zero fun x _ => ?_
    rw [sp_jump_formula, if_neg h]
    norm_num
  rw [z]
  by_cases hi : i ∈ T
  · rw [if_pos hi]
    exact sp_nonneg f T
  simp only [if_neg hi, le_refl]

private lemma sp_sum_le (f : (ι → A) → ℝ) (D : Finset (Finset ι)) :
    (∑ T ∈ D, en f T) ≤ 𝔼 x, f x ^ 2 := by
  calc
    _ ≤ ∑ T, en f T :=
      sum_le_sum_of_subset_of_nonneg (subset_univ D) fun T _ _ => sp_nonneg f T
    _ = _ := UFans.parseval f

lemma low_le (f : (ι → A) → ℝ) (r : ℕ) :
    (𝔼 x, Low r f x ^ 2) ≤ 𝔼 x, f x ^ 2 := by
  unfold Low
  rw [orthsum (Coord f) (clean f)]
  exact sp_sum_le f _

lemma sp_tail_eq (f : (ι → A) → ℝ) (r : ℕ) :
    (𝔼 x, (f x - Low r f x)^2) =
      ∑ T ∈ (univ : Finset (Finset ι)).filter (fun T => ¬ T.card ≤ r), en f T := by
  let D := (univ : Finset (Finset ι)).filter (fun T => ¬ T.card ≤ r)
  have high (x : ι → A) : f x - Low r f x = ∑ T ∈ D, Coord f T x := by
    have e := sum_filter_add_sum_filter_not univ (fun T : Finset ι => T.card ≤ r)
      (fun T => Coord f T x)
    rw [UFans.split] at e
    exact sub_eq_iff_eq_add.mpr (e.symm.trans (add_comm _ _))
  simp_rw [high]
  exact orthsum (Coord f) (clean f) D

lemma sp_en_smooth (s : ℝ) (f : (ι → A) → ℝ) (T : Finset ι) :
    en (smooth s f) T = (s ^ 2) ^ T.card * en f T := by
  simp only [en, coord_smooth, mul_pow, ← mul_expect]
  rw [← pow_mul, Nat.mul_comm T.card 2, pow_mul]

lemma tail_le (f : (ι → A) → ℝ) (r : ℕ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (𝔼 x, (smooth s f x - Low r (smooth s f) x)^2) ≤ (s^2)^(r+1) := by
  let D := (univ : Finset (Finset ι)).filter (fun T => ¬ T.card ≤ r)
  have sqle : s^2 ≤ 1 := pow_le_one₀ hs hs'
  have total : (∑ T ∈ D, en f T) ≤ 1 := by
    refine (sp_sum_le f D).trans (expect_le univ_nonempty fun x _ => ?_)
    exact pow_le_one₀ (hf x).1 (hf x).2
  rw [sp_tail_eq]
  calc
    _ ≤ ∑ T ∈ D, (s^2)^(r+1) * en f T := by
      refine sum_le_sum fun T hT => ?_
      have gt : r+1 ≤ T.card := Nat.lt_of_not_ge (mem_filter.mp hT).2
      rw [sp_en_smooth]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (sq_nonneg s) sqle gt)
        (sp_nonneg f T)
    _ = (s^2)^(r+1) * ∑ T ∈ D, en f T := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_of_le_one_right (by positivity) total

lemma jump_le (f : (ι → A) → ℝ) (S : Finset ι) (i : ι) (r : ℕ)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (𝔼 x, jump (smooth s f) S i x ^ 2) ≤ infLow r f i + (s^2)^(r+1) := by
  rw [← UFans.parseval (jump (smooth s f) S i)]
  change (∑ T, en (jump (smooth s f) S i) T) ≤ _
  rw [← sum_filter_add_sum_filter_not univ (fun T : Finset ι => T.card ≤ r)
    (en (jump (smooth s f) S i))]
  refine add_le_add ?_ ?_
  · simp only [infLow, sum_filter]
    refine sum_le_sum fun T _ => ?_
    by_cases ht : T.card ≤ r
    · simp [ht]
      refine (sp_jump_en _ _ _ _).trans ?_
      by_cases hi : i ∈ T
      · simp only [if_pos hi, sp_en_smooth]
        exact mul_le_of_le_one_left (sp_nonneg f T)
          (pow_le_one₀ (sq_nonneg s) (pow_le_one₀ hs hs'))
      simp only [if_neg hi, le_refl]
    simp [ht]
  · have h := tail_le f r hs hs' hf
    rw [sp_tail_eq] at h
    refine le_trans (sum_le_sum fun T _ => ?_) h
    refine (sp_jump_en _ _ _ _).trans ?_
    by_cases hi : i ∈ T
    · simp only [if_pos hi, le_refl]
    rw [if_neg hi]
    exact sp_nonneg _ _


def varpart (f : (ι → A) → ℝ) (S : Finset ι) : ℝ := 𝔼 x, pin S f x ^ 2

lemma varstep (f : (ι → A) → ℝ) {S : Finset ι} {i : ι} (_hi : i ∉ S) :
    varpart f (insert i S) = varpart f S + 𝔼 x, jump f S i x ^ 2 := by
  have h : (𝔼 x, pin (insert i S) f x * pin S f x) = 𝔼 x, pin S f x^2 := by
    have p := pin_sub (f:=f) (g:=pin S f) (S:=insert i S)
      (pin_stable (subset_insert _ _) f)
    have q := pin_sub (f:=f) (g:=pin S f) (S:=S) (pin_stable (Subset.refl S) f)
    simpa only [sq] using p.trans q.symm
  simp only [varpart,jump, sub_sq, mul_assoc (2:ℝ), expect_add_distrib,expect_sub_distrib,← mul_expect,h]
  ring

def tail (r : ℕ) (f : (ι → A) → ℝ) (x : ι → A) := f x - Low r f x

lemma tailjump (f : (ι → A) → ℝ) (S : Finset ι) (i : ι) (r : ℕ) (x : ι → A) :
    jump (tail r f) S i x = jump f S i x - Low r (jump f S i) x := by
  rw [jump_low]
  simp only [jump,tail,pin,expect_sub_distrib]
  ring

lemma cube_split {a u : ℝ} (v : ℝ) (ap : 0 < a) (hu : |u| ≤ 1) :
    a*|u|^3 ≤ a^2*u^2 + 16*v^4 + 4*a*(u-v)^2 := by
  have t : 0 ≤ a^2*u^2 := by positivity
  have r : 0 ≤ 16*v^4 := by positivity
  have w : 0 ≤ 4*a*(u-v)^2 := by positivity
  have e : 0 ≤ a*u^2 := by positivity
  have h : a*|u|^3 = a*u^2*|u| := by rw [pow_succ, sq_abs]; ring
  rw [h]
  rcases le_total |u| a with l|l
  · linarith only [mul_le_mul_of_nonneg_left l e,r,w]
  rcases le_total (u^2) (4*(u-v)^2) with p|p
  · linarith only [mul_le_of_le_one_right e hu,mul_le_mul_of_nonneg_left p ap.le,t,r]
  have k : u^2 ≤ 4*v^2 := by nlinarith only [p,sq_nonneg (u-2*v)]
  have m : a*u^2*|u| ≤ (u^2)^2 := by
    have id : |u| * (u^2*|u|) = (u^2)^2 := by rw [← mul_assoc,mul_comm |u|,mul_assoc,← sq,sq_abs]; ring
    rw [← id]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right l (by positivity)
  linarith only [m,pow_le_pow_left₀ (sq_nonneg _) k 2,t,w]

lemma cube_cost (lf : Live L f) (atL : Atom L H) (hh : 1 ≤ H) (r : ℕ)
    (hf : ∀ x, |f x| ≤ 1) {a : ℝ} (ap : 0 < a)
    (cap : (𝔼 x, f x^2) ≤ a^2/(144*H)^r) :
    (𝔼 x, |f x|^3) ≤ 17*a*(𝔼 x, f x^2) + 4*(𝔼 x, (f x - Low r f x)^2) := by
  have hp : 0 < H := zero_lt_one.trans_le hh
  have h := expect_le_expect (s:=univ) fun x _ => cube_split (Low r f x) ap (hf x)
  rw [expect_add_distrib,expect_add_distrib,← mul_expect,← mul_expect,← mul_expect,← mul_expect] at h
  have b := low_fourth lf atL hh r
  have o : 0 ≤ 𝔼 x, Low r f x^2 := expect_nonneg fun _ _ => sq_nonneg _
  have d : (144*H)^r * (𝔼 x, f x^2) ≤ a^2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < (144*H)^r)).mp cap
  have p := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ o (low_le f r) 2)
    (show 0 ≤ (144*H)^r by positivity)
  have e := mul_le_mul_of_nonneg_right d (o.trans (low_le f r))
  apply le_of_mul_le_mul_left _ ap
  linarith only [h,b,p,e]

lemma cross_cost {a : ℝ} (ap : 0 < a)
    (h : (𝔼 x, f x^2) ≤ a^2*(𝔼 x, g x^2)) :
    (𝔼 x, |f x| * |g x|) ≤ a*((𝔼 x, f x^2)+(𝔼 x, g x^2)) := by
  have p : 0 ≤ 𝔼 x, (|f x|-a*|g x|)^2 := expect_nonneg fun _ _ => sq_nonneg _
  have id (x) : (|f x|-a*|g x|)^2 =
      f x^2 - 2*a*(|f x| * |g x|)+a^2*g x^2 := by
    rw [sub_sq,sq_abs,mul_pow,sq_abs]; ring
  simp only [id,expect_add_distrib,expect_sub_distrib,← mul_expect] at p
  have d : 0 ≤ 𝔼 x, f x^2 := expect_nonneg fun _ _ => sq_nonneg _
  apply le_of_mul_le_mul_left _ ap
  linarith only [p,h,mul_nonneg (sq_nonneg a) d]

def budget (r : ℕ) (a : ℝ) (f : (ι → A) → ℝ) (S : Finset ι) :=
  17*a*varpart f S + 4*varpart (tail r f) S

def increment (r : ℕ) (a : ℝ) (f : (ι → A) → ℝ) :=
  17*a*(𝔼 x, f x^2) + 4*(𝔼 x, (f x-Low r f x)^2)

lemma inc_base {a : ℝ} (ap : 0 < a) (r : ℕ) (f : (ι → A) → ℝ) :
    a*(𝔼 x, f x^2) ≤ increment r a f := by
  have h : 0 ≤ 𝔼 x, f x^2 := expect_nonneg fun _ _ => sq_nonneg _
  have l : 0 ≤ 𝔼 x, (f x-Low r f x)^2 := expect_nonneg fun _ _ => sq_nonneg _
  unfold increment
  linarith only [mul_nonneg ap.le h,l]

lemma budget_inc (r : ℕ) (a : ℝ) (f : (ι → A) → ℝ)
    {S : Finset ι} {i : ι} (hi : i ∉ S) :
    budget r a f (insert i S) = budget r a f S + increment r a (jump f S i) := by
  simp only [budget,increment,varstep _ hi,tailjump]
  ring

lemma jump_bound (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (S : Finset ι) (i : ι) (x : ι → A) :
    |jump f S i x| ≤ 1 := by
  obtain ⟨a,b⟩ := p_range hf S x
  obtain ⟨c,d⟩ := p_range hf (insert i S) x
  unfold jump
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma charge (lf : Live L f) (rg : Live R g)
    (atL : Atom L H) (atR : Atom R H) (hh : 1 ≤ H) (r : ℕ)
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) {a : ℝ} (ap : 0 < a) (ah : a ≤ 1)
    (small : min (𝔼 x, f x^2) (𝔼 x, g x^2) ≤ a^4/(144*H)^r) :
    (𝔼 x, (|f x|^3+|g x|^3)) ≤ increment r a f + increment r a g ∨
    (𝔼 x, |f x| * |g x|) ≤ increment r a f + increment r a g := by
  have base : a*((𝔼 x, f x^2)+(𝔼 x, g x^2)) ≤ increment r a f + increment r a g :=
    (mul_add _ _ _).le.trans (add_le_add (inc_base ap r f) (inc_base ap r g))
  by_cases h : (𝔼 x, f x^2) ≤ a^2*(𝔼 x, g x^2)
  · exact Or.inr ((cross_cost ap h).trans base)
  by_cases k : (𝔼 x, g x^2) ≤ a^2*(𝔼 x, f x^2)
  · right
    refine le_trans ?_ base
    simpa only [mul_comm (|g _|) (|f _|),add_comm (𝔼 x, g x^2)] using cross_cost ap k
  have hp : 0 < H := zero_lt_one.trans_le hh
  have less : a^4/(144*H)^r ≤ a^2/(144*H)^r :=
    div_le_div_of_nonneg_right (pow_le_pow_of_le_one ap.le ah (by decide)) (by positivity)
  have shrink (x : ℝ) (b : a^2*x ≤ a^4/(144*H)^r) : x ≤ a^2/(144*H)^r := by
    apply le_of_mul_le_mul_left _ (pow_pos ap 2)
    rw [← mul_div_assoc,← pow_add]
    exact b
  left
  rw [expect_add_distrib]
  refine add_le_add (cube_cost lf atL hh r hf ap ?_) (cube_cost rg atR hh r hg ap ?_)
  · rcases min_le_iff.mp small with l|l
    · exact l.trans less
    exact shrink _ ((le_of_not_ge k).trans l)
  · rcases min_le_iff.mp small with l|l
    · exact shrink _ ((le_of_not_ge h).trans l)
    exact l.trans less

end
end UPulse
open UFans Finset UPulse
open scoped BigOperators

theorem ulam_cell_jump_charge {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
    {L R : ι → A → A → Prop} {H ρ : ℝ} {f g : (ι → A) → ℝ}
    (gap : Gap L R ρ) (rp : 0 ≤ ρ) (hh : 1 ≤ H)
    (atL : Atom L H) (atR : Atom R H)
    (lf : Live L f) (rg : Live R g) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (k r : ℕ) (kr : ((k:ℝ)+2)*ρ ≤ k+1) (a : ℝ) (ap : 0 < a) (ah : a ≤ 1)
    {S : Finset ι} {i : ι} (hi : i ∉ S)
    (small : min (𝔼 x, jump f S i x^2) (𝔼 x, jump g S i x^2) ≤ a^4/(144*H)^r) :
    pot k f g S + loss k*(budget r a f S+budget r a g S) ≤
    pot k f g (insert i S) + loss k*(budget r a f (insert i S)+budget r a g (insert i S)) := by
  have t := charge (jump_live lf S i) (jump_live rg S i) atL atR hh r
    (jump_bound hf S i) (jump_bound hg S i) ap ah small
  obtain ⟨m,n⟩ := ulam_cell_power_step gap rp lf rg hf hg k kr hi
  rw [budget_inc r a f hi,budget_inc r a g hi]
  rcases t with p|p
  · linarith only [m,mul_le_mul_of_nonneg_left p (loss_pos k).le]
  linarith only [n,mul_le_mul_of_nonneg_left p (loss_pos k).le]

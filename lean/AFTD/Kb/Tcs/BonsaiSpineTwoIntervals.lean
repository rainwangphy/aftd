import AFTD.Prelude

/-!
# bonsai_spine_two_intervals

Topic: combinatorics   Node: 6bd6e997e059

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2536. Two different intervals of scalar hooks for the same pair of trees avoid a general pole-center test.

For a finite set A of offset and coefficient pairs, write f_A(x)=∑ c/(x−b) and M_A(j)=∑ c b^j. Suppose x,y and y−x tend to positive infinity and x/y tends to r. Suppose f_A(x)+f_B(y)=0 eventually, with the two sets having vanishing moments below k and at least one nonzero kth moment. If r differs from one, suppose also f_C(y)+∑_p f_{P_p}(z_p)=0 eventually for a fixed finite index set. Every z_p tends to positive infinity and (y−x)/z_p converges. Set C has nonzero moment a and vanishing moments below a, and every P_p has zero moments through a. These assumptions are contradictory.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace BonsaiPathBand
open Filter Finset
open scoped Topology
noncomputable section
set_option maxHeartbeats 600000

abbrev Band := Finset (ℝ × ℝ)
def moment (A : Band) (k : ℕ) : ℝ := ∑ p ∈ A, p.2 * p.1^k
def weight (A : Band) (k : ℕ) (x : ℝ) : ℝ := ∑ p ∈ A, p.2 * p.1^k / (x-p.1)
def readBand (A : Band) (x : ℝ) := weight A 0 x

variable {x y : ℕ → ℝ} {k : ℕ} {A B : Band}

lemma balance (A : Band) (k : ℕ) (hx : Tendsto x atTop atTop) :
    ∀ᶠ i in atTop, x i * weight A k (x i) = moment A k + weight A (k+1) (x i) := by
  have a : ∀ᶠ i in atTop, ∀ p ∈ A, p.1 < x i :=
    (eventually_all_finset A).2 fun p _ => hx.eventually (eventually_gt_atTop p.1)
  filter_upwards [a] with i hi
  unfold weight moment
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have g : x i - p.1 ≠ 0 := (sub_pos.mpr (hi p hp)).ne'
  rw [pow_succ]
  field_simp
  ring

lemma reset (A : Band) (k : ℕ) (hx : Tendsto x atTop atTop)
    (van : ∀ j < k, moment A j = 0) :
    ∀ᶠ i in atTop, x i^k * readBand A (x i) = weight A k (x i) := by
  induction k with
  | zero => simp [readBand]
  | succ k ih =>
    filter_upwards [ih (fun j hj => van j (by omega)), balance A k hx] with i a b
    rw [pow_succ', mul_assoc, a, b, van k (by omega), zero_add]

lemma decays (A : Band) (k : ℕ) (hx : Tendsto x atTop atTop) :
    Tendsto (fun i => weight A k (x i)) atTop (𝓝 0) := by
  have f (p : ℝ × ℝ) (_ : p ∈ A) :
      Tendsto (fun i => p.2 * p.1^k / (x i-p.1)) atTop (𝓝 0) := by
    have g : Tendsto (fun i => x i - p.1) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [hx.eventually (eventually_ge_atTop (b+p.1))] with i hi
      exact le_sub_iff_add_le.mpr hi
    exact tendsto_const_nhds.div_atTop g
  simpa only [sum_const_zero, weight] using tendsto_finsetSum A f

lemma leading (A : Band) (k : ℕ) (hx : Tendsto x atTop atTop)
    (van : ∀ j < k, moment A j = 0) :
    Tendsto (fun i => x i^(k+1) * readBand A (x i)) atTop (𝓝 (moment A k)) := by
  have h : Tendsto (fun i => moment A k + weight A (k+1) (x i)) atTop (𝓝 (moment A k)) := by
    simpa only [add_zero] using (decays A (k+1) hx).const_add (moment A k)
  apply h.congr'
  filter_upwards [reset A k hx van, balance A k hx] with i hi g
  simp only [pow_succ',mul_assoc,hi,g]

lemma errorTerm (A : Band) (k : ℕ) (hx : Tendsto x atTop atTop)
    (van : ∀ j < k, moment A j = 0) :
    Tendsto (fun i => x i * (x i^(k+1) * readBand A (x i) - moment A k))
      atTop (𝓝 (moment A (k+1))) := by
  have h : Tendsto (fun i => moment A (k+1) + weight A (k+1+1) (x i)) atTop
      (𝓝 (moment A (k+1))) := by
    simpa only [add_zero] using (decays A (k+1+1) hx).const_add (moment A (k+1))
  apply h.congr'
  filter_upwards [reset A k hx van, balance A k hx, balance A (k+1) hx] with i hi g c
  rw [pow_succ',mul_assoc,hi,g,add_sub_cancel_left,c]

lemma changeScale (A : Band) (k : ℕ) (hx : Tendsto x atTop atTop)
    (van : ∀ j < k, moment A j = 0)
    {l : ℝ} (rat : Tendsto (fun i => y i / x i) atTop (𝓝 l)) :
    Tendsto (fun i => y i^(k+1) * readBand A (x i)) atTop (𝓝 (l^(k+1)*moment A k)) := by
  apply ((rat.pow (k+1)).mul (leading A k hx van)).congr'
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with i hi
  rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hi.ne')]

lemma compete (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop)
    (sep : Tendsto (fun i => y i - x i) atTop atTop)
    (ma : ∀ j < k, moment A j = 0) (mb : ∀ j < k, moment B j = 0)
    (nz : moment A k ≠ 0 ∨ moment B k ≠ 0)
    (rat : Tendsto (fun i => x i / y i) atTop (𝓝 1))
    (eq : ∀ᶠ i in atTop, readBand A (x i) + readBand B (y i) = 0) :
    False := by
  have s : moment A k + moment B k = 0 := by
    have t := (leading A k hx ma).add (changeScale B k hy mb rat)
    rw [one_pow, one_mul] at t
    apply tendsto_nhds_unique t
    apply tendsto_const_nhds.congr'
    filter_upwards [eq] with i e
    rw [← mul_add,e,mul_zero]
  have z : moment B k ≠ 0 := by
    intro e
    exact nz.elim (fun w => w (by linarith)) (fun w => w e)
  let d : ℕ → ℝ := fun i => y i * (1 - (x i / y i)^(k+1))
  have top : Tendsto d atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ sep
    filter_upwards [hx.eventually (eventually_gt_atTop 0),sep.eventually (eventually_gt_atTop 0)]
      with i a b
    have u : x i ≤ y i := by linarith
    have p : 0 < y i := a.trans_le u
    have j : (x i / y i)^(k+1) ≤ x i/y i := by
      have r : x i/y i ≤ 1 := (div_le_one p).2 u
      have r' : 0 ≤ x i/y i := div_nonneg a.le p.le
      rw [pow_succ]
      exact mul_le_of_le_one_left r' (pow_le_one₀ r' r)
    have w := mul_le_mul_of_nonneg_left j p.le
    rw [mul_div_cancel₀ _ p.ne'] at w
    unfold d
    linarith
  have ry : Tendsto (fun i => y i / x i) atTop (𝓝 1) := by
    simpa only [inv_div,inv_one] using rat.inv₀ (by norm_num : (1:ℝ) ≠ 0)
  have fin := (((ry.mul (errorTerm A k hx ma)).add
    ((rat.pow (k+1)).mul (errorTerm B k hy mb))).div_const (moment B k))
  have lim : Tendsto d atTop (𝓝 ((1 * moment A (k + 1) + 1 ^ (k + 1) *
      moment B (k + 1)) / moment B k)) := by
    apply fin.congr'
    filter_upwards [hx.eventually (eventually_gt_atTop 0),hy.eventually (eventually_gt_atTop 0),eq]
      with i a b e
    dsimp [d]
    have g : moment A k = -moment B k := by linarith
    have j : readBand A (x i) = -readBand B (y i) := by linarith
    rw [g,j,div_pow]
    field_simp
    ring
  exact not_tendsto_atTop_of_tendsto_nhds lim top

end
end BonsaiPathBand

namespace BonsaiPathBand
open Filter Finset
open scoped Topology
noncomputable section
set_option maxHeartbeats 600000

lemma smallTail (C : Band) (a : ℕ) {u y : ℕ → ℝ}
    (hy : Tendsto y atTop atTop)
    (mc : moment C a ≠ 0) (vc : ∀ j < a, moment C j = 0)
    (P : ℕ → Band) (z : ℕ → ℕ → ℝ) (s : Finset ℕ)
    (vp : ∀ p ∈ s, ∀ j ≤ a, moment (P p) j = 0)
    (up : ∀ p ∈ s, Tendsto (z p) atTop atTop)
    (rp : ∀ p ∈ s, ∃ r : ℝ, Tendsto (fun i => u i / z p i) atTop (𝓝 r))
    (eq : ∀ᶠ i in atTop, readBand C (y i) + ∑ p ∈ s, readBand (P p) (z p i) = 0)
    {l : ℝ} (rat : Tendsto (fun i => u i / y i) atTop (𝓝 l)) : l = 0 := by
  have one (p : ℕ) (hp : p ∈ s) : Tendsto
      (fun i => u i^(a+1) * readBand (P p) (z p i)) atTop (𝓝 0) := by
    obtain ⟨r, hr⟩ := rp p hp
    have g := changeScale (P p) a (up p hp) (fun j h => vp p hp j h.le) hr
    rwa [vp p hp a le_rfl, mul_zero] at g
  have rest : Tendsto (fun i => ∑ p ∈ s, u i^(a+1) * readBand (P p) (z p i)) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum s one
  have zero : l^(a+1) * moment C a + 0 = 0 := by
    apply tendsto_nhds_unique ((changeScale C a hy vc rat).add rest)
    apply tendsto_const_nhds.congr'
    filter_upwards [eq] with i e
    rw [← mul_sum, ← mul_add, e, mul_zero]
  rw [add_zero] at zero
  exact (pow_eq_zero_iff (by omega : a + 1 ≠ 0)).mp ((mul_eq_zero.mp zero).resolve_right mc)

end
end BonsaiPathBand

open BonsaiPathBand Filter Topology in
theorem bonsai_spine_two_intervals (x y : ℕ → ℝ)
    (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop)
    (sep : Tendsto (fun i => y i - x i) atTop atTop)
    (r : ℝ) (rat : Tendsto (fun i => x i / y i) atTop (𝓝 r))
    (A B : Band) (k : ℕ)
    (ma : ∀ j < k, moment A j = 0) (mb : ∀ j < k, moment B j = 0)
    (nz : moment A k ≠ 0 ∨ moment B k ≠ 0)
    (eq : ∀ᶠ i in atTop, readBand A (x i) + readBand B (y i) = 0)
    (C : Band) (a : ℕ) (mc : moment C a ≠ 0) (vc : ∀ j < a, moment C j = 0)
    (P : ℕ → Band) (z : ℕ → ℕ → ℝ) (s : Finset ℕ)
    (vp : ∀ p ∈ s, ∀ j ≤ a, moment (P p) j = 0)
    (up : ∀ p ∈ s, Tendsto (z p) atTop atTop)
    (rp : ∀ p ∈ s, ∃ t : ℝ, Tendsto (fun i => (y i-x i) / z p i) atTop (𝓝 t))
    (eq' : r ≠ 1 → ∀ᶠ i in atTop, readBand C (y i) + ∑ p ∈ s, readBand (P p) (z p i) = 0) :
    False := by
  by_cases h : r = 1
  · subst r
    exact compete hx hy sep ma mb nz rat eq
  have t : Tendsto (fun i => (y i - x i) / y i) atTop (𝓝 (1-r)) := by
    apply (rat.const_sub 1).congr'
    filter_upwards [hy.eventually (eventually_gt_atTop 0)] with i hi
    rw [sub_div, div_self hi.ne']
  have q := smallTail C a hy mc vc P z s vp up rp (eq' h) t
  exact h (sub_eq_zero.mp q).symm

import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceSortedSlots
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExceptionsLow
import AFTD.Kb.GameTheoryEconomics.HalfBundlePricePairInterpolation
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceBalancedPair
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneException
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.Lottery

/-!
# half_bundle_price_skew

Topic: fair_division   Node: 8cf76d22228b

Provenance: helper lemma. OP-4146. Sorted slots and the rectangle tests in wider.md. Uses the full lower range in half_bundle_lottery_two_exceptions_low and the compatible-pair bound in half_bundle_price_pair_interpolation.

For nonnegative per-good bounds b,d of sum at most one, the two-menu price inequality holds at full residual matching load under either of these tests. Either min(b,d) ≤ 1/6 and 10bd ≤ 1−min(b,d), or 12bd ≤ 1 and (12(b+d)+1)t−t² ≤ 14 for every real t ≥ 1 with bt ≤ 1 and dt ≤ 1.
-/

open Finset HalfReserve HalfPair
set_option maxHeartbeats 2100000
namespace HalfSorted
lemma skew {b d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/6) (hp : 10*b*d ≤ 1-d) :
    ∃ K, HalfScale.permits b d K ∧ K*(2*b*d) ≤ 1/6 := by
  have hd0 : 0 < 6*(1-d) := by linarith
  let K := 5 / (6*(1-d))
  have hk : 0 ≤ K := by unfold K; positivity
  have eq : K * (6*(1-d)) = 5 := div_mul_cancel₀ _ hd0.ne'
  have hu : K ≤ 1 := (div_le_iff₀ hd0).mpr (by linarith)
  refine ⟨K,⟨hk,?_⟩,?_⟩
  · intro x y z hx hy hz hr _
    rcases le_or_gt (x+y) (7/6) with h|h
    · exact h.trans (le_add_of_nonneg_right (mul_nonneg hk hz))
    have h1 : 0 ≤ 1-K*(y-d) := by
      linarith only [hu,mul_le_mul_of_nonneg_left (show y-d ≤ 1 by linarith) hk]
    linarith only [mul_le_mul_of_nonneg_left hr hk,eq,
      mul_nonneg (sub_nonneg.mpr hx) h1,mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hu)]
  · unfold K
    rw [div_mul_eq_mul_div,div_le_iff₀ hd0]
    linarith

lemma flip {b d K : ℝ} (h : HalfScale.permits b d K) : HalfScale.permits d b K := by
  refine ⟨h.1,fun x y z hx hy hz hr hc => ?_⟩
  rw [add_comm x y]
  exact h.2 y x z hy hx hz (by linarith) (by linarith)

end HalfSorted

namespace HalfSorted
open HalfMenus

lemma diagonal {b d x y z : ℝ} (hb : 0 < b) (hd : 0 < d) (hc : b+d ≤ 1)
    (hm : 12*b*d ≤ 1)
    (test : ∀ t : ℝ, 1 ≤ t → b*t ≤ 1 → d*t ≤ 1 → (12*(b+d)+1)*t - t^2 ≤ 14)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : x*y-b*y ≤ z)
    (ord : b*y ≤ d*x) (hs : 7/6 < x+y) :
    12*b*d*(x+y-7/6) ≤ z := by
  have hi : b ≤ x := by
    by_contra! h
    have h1 : d < y := by linarith
    linarith only [ord,mul_lt_mul_of_pos_left h1 hb,mul_lt_mul_of_pos_left h hd]
  have diag (t : ℝ) (ht : 1 ≤ t) (h1 : b*t ≤ 1) (h2 : d*t ≤ 1) :
      12*b*d*(b*t+d*t-7/6) ≤ (b*t-b)*(d*t) := by
    linarith only [mul_le_mul_of_nonneg_left (test t ht h1 h2) (mul_nonneg hb.le hd.le)]
  rcases le_or_gt (12*b*d) (x-b) with h|h
  · linarith only [hx,hz,mul_le_mul_of_nonneg_right h (show 0 ≤ y by linarith),
      mul_le_mul_of_nonneg_left (show x ≤ 7/6 by linarith) (show 0 ≤ 12*b*d by positivity)]
  let t := x/b
  have he : b*t = x := mul_div_cancel₀ _ hb.ne'
  have hyt : y ≤ d*t := by
    apply le_of_mul_le_mul_left _ hb
    rw [mul_left_comm b d t,he]
    exact ord
  rcases le_or_gt (d*t) 1 with hdt|hdt
  · have h1 := diag t ((le_div_iff₀ hb).mpr (by linarith)) (he.trans_le hx) hdt
    rw [he] at h1
    linarith only [hz,h1,mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hyt)]
  let u := 1/d
  have hd' : d*u = 1 := mul_div_cancel₀ _ hd.ne'
  have hut : u ≤ t := (le_div_iff₀' hb).mpr (by
    apply le_of_mul_le_mul_left _ hd
    rw [mul_left_comm d b u,hd']
    have hb' := mul_lt_mul_of_pos_left hdt hb
    rw [mul_left_comm b d t,he] at hb'
    linarith)
  have hu : b*u ≤ x := (mul_le_mul_of_nonneg_left hut hb.le).trans he.le
  have h1 := diag u ((le_div_iff₀ hd).mpr (by linarith)) (hu.trans hx) hd'.le
  rw [hd'] at h1
  linarith only [hz,h1,mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hy),
    mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hu)]

lemma rates {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hc : b+d ≤ 1)
    (good : (min b d ≤ 1/6 ∧ 10*b*d ≤ 1-min b d) ∨
      (12*b*d ≤ 1 ∧ ∀ t : ℝ, 1 ≤ t → b*t ≤ 1 → d*t ≤ 1 → (12*(b+d)+1)*t - t^2 ≤ 14)) :
    ∃ K, HalfScale.permits b d K ∧ K*(2*b*d) ≤ 1/6 := by
  rcases good with small|⟨hm,test⟩
  · rcases le_total d b with h|h
    · rw [min_eq_right h] at small
      exact skew hd small.1 small.2
    rw [min_eq_left h] at small
    obtain ⟨K,hK,hp⟩ := skew (b:=d) hb small.1 (by linarith only [small.2])
    exact ⟨K,flip hK,by linarith only [hp]⟩
  rcases hb.eq_or_lt with e|hb'
  · exact ⟨1,HalfScale.unit hb hd (.inl (by linarith)),by rw [← e]; norm_num⟩
  rcases hd.eq_or_lt with e|hd'
  · exact ⟨1,HalfScale.unit hb hd (.inr (by linarith)),by rw [← e]; norm_num⟩
  have hpos : 0 < 12*b*d := by positivity
  refine ⟨1/(12*b*d),⟨by positivity,?_⟩,?_⟩
  · intro x y z hx hy hz hr hq
    rcases le_or_gt (x+y) (7/6) with h|h
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    rw [← sub_le_iff_le_add',div_mul_eq_mul_div,le_div_iff₀ hpos,one_mul,mul_comm]
    rcases le_total (b*y) (d*x) with ht|ht
    · exact diagonal hb' hd' hc hm test hx hy hq ht h
    have test' : ∀ t : ℝ, 1 ≤ t → d*t ≤ 1 → b*t ≤ 1 → (12*(d+b)+1)*t - t^2 ≤ 14 := by
      intro t h1 h2 h3
      rw [add_comm d b]
      exact test t h1 h3 h2
    linarith only [diagonal hd' hb' (by linarith) (by linarith) test' hy hx
      (z:=z) (by linarith only [hr]) ht (by linarith only [h])]
  · rw [div_mul_eq_mul_div,div_le_iff₀ hpos]
    linarith

end HalfSorted
open HalfMenus

lemma HalfSorted.simple_region {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hc : b+d ≤ 1)
    (h : min b d ≤ 1/10 ∨ (b+d ≤ 2/3 ∧ min b d ≤ 1/6) ∨ (12*(b+d)+1)^2 ≤ 56) :
    (min b d ≤ 1/6 ∧ 10*b*d ≤ 1-min b d) ∨
    (12*b*d ≤ 1 ∧ ∀ t : ℝ, 1 ≤ t → b*t ≤ 1 → d*t ≤ 1 → (12*(b+d)+1)*t - t^2 ≤ 14) := by
  have hmin : 0 ≤ min b d := le_min hb hd
  have hid : b*d = (b+d-min b d)*min b d := by
    rcases le_total b d with he|he
    · rw [min_eq_left he]; ring
    rw [min_eq_right he]; ring
  rcases h with h|⟨h,h'⟩|h
  · left
    refine ⟨by linarith,?_⟩
    have hl : 0 ≤ b+d-min b d := by linarith [min_le_left b d]
    linarith only [hc,hid,mul_le_mul_of_nonneg_left h hl]
  · left
    refine ⟨h',?_⟩
    linarith only [hid,mul_le_mul_of_nonneg_right h hmin,
      mul_nonneg (show 0 ≤ 1-6*min b d by linarith) (show 0 ≤ 1-5/3*min b d by linarith)]
  · right
    constructor
    · have hi : b+d ≤ 11/20 := by nlinarith only [h,sq_nonneg (b+d-11/20)]
      nlinarith only [mul_self_le_mul_self (add_nonneg hb hd) hi,sq_nonneg (b-d)]
    intro t _ _ _
    linarith only [h,sq_nonneg (2*t-(12*(b+d)+1))]

theorem half_bundle_price_skew
    {n m : ℕ} (b d W : ℝ) (f x : Fin n → Fin m → ℝ)
    (p q g h' u v : Finset (Fin m) → ℝ)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (total : b+d ≤ 1)
    (good : (min b d ≤ 1/6 ∧ 10*b*d ≤ 1-min b d) ∨
      (12*b*d ≤ 1 ∧ ∀ t : ℝ, 1 ≤ t → b*t ≤ 1 → d*t ≤ 1 → (12*(b+d)+1)*t - t^2 ≤ 14))
    (hf : ∀ i e, 0 ≤ f i e) (hx : ∀ i e, 0 ≤ x i e)
    (hr : ∀ i, (∑ e, x i e) ≤ 1)
    (hc : ∀ e, (∑ i, x i e) ≤ 1 - (b + d))
    (hp : p ∈ Lottery ℝ (Finset (Fin m))) (hq : q ∈ Lottery ℝ (Finset (Fin m)))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d)
    (hg : Monotone g) (hh : Monotone h') (hg0 : g ∅ = 0) (hh0 : h' ∅ = 0)
    (hu : ∀ S, 0 ≤ u S) (hv : ∀ S, 0 ≤ v S)
    (hs : ∀ S A B, S ⊆ A ∪ B → u S ≤ g A ∨ u S ≤ g B)
    (ht : ∀ S A B, S ⊆ A ∪ B → v S ≤ h' A ∨ v S ≤ h' B)
    (hw : ∀ (a : Fin n → Option (Fin m)) (A B : Finset (Fin m)), Disjoint A B →
      (∀ i j e, a i = some e → a j = some e → i = j) →
      (∀ i e, e ∈ A ∪ B → a i ≠ some e) →
      (∑ i, (a i).elim 0 (f i)) + g A + h' B ≤ W) :
    (6/7 : ℝ) *
      ((∑ i, ∑ e, x i e * f i e) + (∑ S, u S * p S) + (∑ S, v S * q S)) ≤ W := by
  rcases le_or_gt (b+d) (27/50) with h|h
  · exact half_bundle_price_low b d W f x p q g h' u v hb hd h hf hx hr hc hp hq hp' hq'
      hg hh hg0 hh0 hu hv hs ht hw
  obtain ⟨K,hK,hpay⟩ := HalfSorted.rates hb hd total good
  let w := 7/6-(b+d)
  let l := b+d-1/6
  have hw0 : 0 < w := by unfold w; linarith
  have hsum : w+l = 1 := by unfold w l; ring
  have hslot : ∃ a c, valid a ∧ valid c ∧ apart a c ∧
      revenue f x ≤ w * (∑ i, HalfPair.price f a c i) + l * (∑ i, low f a c i) := by
    rcases le_total w l with hl|hl
    · exact half_bundle_price_sorted_slots f x hf hx hr w l hw0 hl hsum
        (fun e => by unfold w; linarith only [hc e])
    obtain ⟨a,c,ha,hc',hap,hh'⟩ := HalfScale.weighted f x (t:=1) hx hr
      (fun e => by linarith only [hc e,h]) zero_le_one le_rfl hl
    rw [one_mul,hsum,one_mul] at hh'
    exact ⟨a,c,ha,hc',hap,hh'⟩
  obtain ⟨a,c,ha,hc',hap,hv'⟩ := hslot
  have cap : ∀ z A B, Disjoint A B → valid z → avoids z (A ∪ B) →
      score f z + g A + h' B ≤ W := by
    intro z A B dis hz hav
    have he (i) : worth f i (z i) = (z i).elim 0 (f i) := by cases z i <;> rfl
    simpa only [score,he] using hw z A B dis hz hav
  have hp0 := HalfScale.priced hf ha hc' hap hb hd hK hp hq hp' hq' hg hh hg0 hh0
    (u:=u) (v:=v) hs ht cap
  have h0 : 0 ≤ ∑ i, low f a c i := sum_nonneg fun i _ => HalfPair.low_nn hf _ _ i
  unfold w l at hv'
  unfold revenue at hv'
  linarith only [hp0,hv',mul_le_mul_of_nonneg_right hpay h0]

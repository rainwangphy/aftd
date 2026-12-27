import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceZoneAverage
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact

/-!
# half_bundle_price_zone_bound

Topic: fair_division   Node: 9ae0a050d13a

Provenance: helper lemma. Helper for the two exceptional menus price estimate for OP-4146. Recovered from the earlier IN-2954 scratch proof.

For two lotteries with positive item caps summing to at most a third, fix a set Z of size two to four. The sum of the mean fees of the traces, each the integer part of half its size after removing one item if possible, and the independent mean excess of the joint quota over one plus both fees is at most (|Z|−1)/6. The quota is the minimum of the union size and the two bounds obtained by adding either trace size to the rounded-up half of the other.
-/

open scoped Classical
set_option maxHeartbeats 2400000
namespace HalfZone

def fee (k : ℕ) : ℕ := (k - 1) / 2

private lemma product_bound {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hbd : b + d ≤ 1/3) : b*d ≤ 1/36 := by
  have h := mul_self_le_mul_self (add_nonneg hb hd) hbd
  nlinarith only [h, sq_nonneg (b-d)]

private lemma short_budget {N : ℕ} {b d : ℝ} (hn : 2 ≤ N) (hu : N ≤ 4)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : b+d ≤ 1/3) :
    (1:ℝ) * N * ((N:ℝ)-1) * b * d ≤ ((N:ℝ)-1)/6 := by
  have lo : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hi : (N:ℝ) ≤ 4 := by exact_mod_cast hu
  have h : (N:ℝ) * (b*d) ≤ 1/6 := by
    linarith only [mul_le_mul_of_nonneg_right hi (mul_nonneg hb hd),
      product_bound hb hd hbd]
  have nn : 0 ≤ (N:ℝ)-1 := by linarith only [lo]
  calc
    _ = ((N:ℝ)-1) * ((N:ℝ) * (b*d)) := by ring
    _ ≤ ((N:ℝ)-1) * (1/6) := mul_le_mul_of_nonneg_left h nn
    _ = _ := by ring

-- On a mixed pair of traces, each unit of extra cost has at least two
-- ordered pairs of distinct goods. For four goods complete the square in b.
private lemma mixed_budget {N : ℕ} {b d : ℝ} (hn : 3 ≤ N) (hu : N ≤ 4)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : b+d ≤ 1/3) :
    (1/2:ℝ) * N * ((N:ℝ)-1) * b * d ≤ ((N:ℝ)-1)/6 - (N:ℝ)*b/3 := by
  rcases (show N = 3 ∨ N = 4 by omega) with h | h
  · subst N
    have hb' : b ≤ 1/3 := by linarith only [hd,hbd]
    norm_num only [Nat.cast_ofNat]
    linarith only [hbd, mul_le_mul_of_nonneg_right hb' hd]
  · subst N
    norm_num only [Nat.cast_ofNat]
    nlinarith only [mul_le_mul_of_nonneg_left hbd hb, sq_nonneg (b-5/18)]

-- Two large traces leave no extra cost at N=3 and at most one unit at N=4.
private lemma long_budget {N : ℕ} {b d : ℝ} (hn : 3 ≤ N) (hu : N ≤ 4)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : b+d ≤ 1/3) :
    (((N:ℝ)-3)/6) * N * ((N:ℝ)-1) * b * d ≤
      ((N:ℝ)-1)/6 - (N:ℝ)*b/3 - (N:ℝ)*d/3 := by
  rcases (show N = 3 ∨ N = 4 by omega) with h | h
  · subst N
    norm_num
    linarith only [hbd]
  · subst N
    norm_num only [Nat.cast_ofNat]
    linarith only [hbd, product_bound hb hd hbd]

private lemma large_fee {N k : ℕ} {b : ℝ} (hb : 0 ≤ b) (hk : 3 ≤ k) (hu : k ≤ 4) :
    (N:ℝ)*b*(fee k : ℝ)/k ≤ (N:ℝ)*b/3 := by
  have h : (3:ℝ) ≤ k := by exact_mod_cast hk
  have e : fee k = 1 := by unfold fee; omega
  rw [e, Nat.cast_one, mul_one]
  exact div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg N) hb) (by norm_num) h

private lemma apply_budget {N z w : ℕ} {b d c U : ℝ} (hn : 2 ≤ N)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hz : (z:ℝ) ≤ (w:ℝ)*c)
    (hu : c * N * ((N:ℝ)-1) * b * d ≤ U) :
    (z:ℝ) * N * ((N:ℝ)-1) * b * d ≤ (w:ℝ)*U := by
  have lo : (2:ℝ) ≤ N := by exact_mod_cast hn
  have nn : 0 ≤ (N:ℝ)-1 := by linarith only [lo]
  calc
    _ ≤ ((w:ℝ)*c) * N * ((N:ℝ)-1) * b * d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz
          (Nat.cast_nonneg N)) nn) hb) hd
    _ = (w:ℝ) * (c * N * ((N:ℝ)-1) * b * d) := by simp only [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg w)

private lemma half_ratio {z w : ℕ} (h : 2*z ≤ w) : (z:ℝ) ≤ (w:ℝ)*(1/2) := by
  have p : ((2*z : ℕ):ℝ) ≤ (w:ℝ) := Nat.cast_le.mpr h
  simp only [Nat.cast_mul, Nat.cast_ofNat] at p
  linarith only [p]

set_option maxHeartbeats 600000 in
/-- In a zone of two to four goods the extra cost of a joint grant can be
distributed over ordered pairs of distinct goods from the two traces.
Here k and l count the traces, r their intersection and j the joint grant.
Empty traces and the case of zero distinct pairs are allowed. -/
theorem ordered_pairs {N k l j r : ℕ} {b d : ℝ}
    (hn : 2 ≤ N) (hu : N ≤ 4) (hk : k ≤ N) (hl : l ≤ N)
    (hrk : r ≤ k) (hrl : r ≤ l) (hU : k+l ≤ N+r)
    (hj : j ≤ k+l-r)
    (hj' : j ≤ (k+1)/2 + l)
    (hj₂ : j ≤ k + (l+1)/2)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : b+d ≤ 1/3) :
    ((j-1-fee k-fee l : ℕ) : ℝ) * N * ((N:ℝ)-1) * b * d ≤
      ((k*l-r : ℕ) : ℝ) *
        (((N:ℝ)-1)/6 - (N:ℝ)*b*(fee k : ℝ)/k - (N:ℝ)*d*(fee l : ℝ)/l) := by
  let z := j-1-fee k-fee l
  have zk : z ≤ k := by dsimp only [z,fee]; omega
  have zl : z ≤ l := by dsimp only [z,fee]; omega
  by_cases sk : k ≤ 2
  · have ek : fee k = 0 := by unfold fee; omega
    by_cases sl : l ≤ 2
    · have el : fee l = 0 := by unfold fee; omega
      refine apply_budget (c:=1) hn hb hd ?_ ?_
      · rw [mul_one]
        apply Nat.cast_le.mpr
        change z ≤ k*l-r
        have zj : z ≤ j-1 := by dsimp only [z]; omega
        by_cases k2 : 2 ≤ k
        · have km := Nat.mul_le_mul_right l k2
          omega
        by_cases l2 : 2 ≤ l
        · have lm := Nat.mul_le_mul_left k l2
          omega
        by_cases k0 : k = 0
        · omega
        have e : k*l = l := by rw [show k = 1 by omega, one_mul]
        omega
      · simpa only [ek,el,Nat.cast_zero,mul_zero,zero_div,sub_zero] using
          short_budget hn hu hb hd hbd
    · have l3 : 3 ≤ l := by omega
      refine apply_budget (c:=1/2) hn hb hd ?_ ?_
      · apply half_ratio
        change 2*z ≤ k*l-r
        have lm := Nat.mul_le_mul_left k l3
        omega
      · rw [ek, Nat.cast_zero, mul_zero, zero_div, sub_zero, mul_right_comm _ b d]
        exact (mixed_budget (l3.trans hl) hu hd hb (by linarith only [hbd])).trans
          (sub_le_sub_left (large_fee (N:=N) hd l3 (hl.trans hu)) _)
  · have k3 : 3 ≤ k := by omega
    by_cases sl : l ≤ 2
    · have el : fee l = 0 := by unfold fee; omega
      refine apply_budget (c:=1/2) hn hb hd ?_ ?_
      · apply half_ratio
        change 2*z ≤ k*l-r
        have km := Nat.mul_le_mul_right l k3
        omega
      · rw [el, Nat.cast_zero, mul_zero, zero_div, sub_zero]
        exact (mixed_budget (k3.trans hk) hu hb hd hbd).trans
          (sub_le_sub_left (large_fee (N:=N) hb k3 (hk.trans hu)) _)
    · have l3 : 3 ≤ l := by omega
      have n3 := k3.trans hk
      refine apply_budget (c:=((N:ℝ)-3)/6) hn hb hd ?_ ?_
      · have pairs : 6 ≤ k*l-r := by
          have km := Nat.mul_le_mul_right l k3
          omega
        have extra : z ≤ N-3 := by dsimp only [z,fee]; omega
        have count : ((6*z : ℕ) : ℝ) ≤ (((k*l-r)*(N-3) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.mul_le_mul pairs extra)
        simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub n3] at count
        change (z:ℝ) ≤ ((k*l-r : ℕ) : ℝ) * (((N:ℝ)-3)/6)
        linarith only [count]
      · exact (long_budget n3 hu hb hd hbd).trans
          (sub_le_sub (sub_le_sub_left (large_fee (N:=N) hb k3 (hk.trans hu)) _)
            (large_fee (N:=N) hd l3 (hl.trans hu)))

end HalfZone


namespace HalfZone
noncomputable section
open Finset HalfMenus
variable {m : ℕ}
set_option maxHeartbeats 2400000

def hits (Z S : Bundle m) := (S ∩ Z).card
def both (Z S T : Bundle m) := ((S ∩ Z) ∩ T).card
def quota (Z S T : Bundle m) :=
  min (hits Z S + hits Z T - both Z S T)
    (min ((hits Z S + 1)/2 + hits Z T) (hits Z S + (hits Z T + 1)/2))
def extra (Z S T : Bundle m) := quota Z S T - 1 - fee (hits Z S) - fee (hits Z T)
def solo (Z : Bundle m) (b : ℝ) (S : Bundle m) : ℝ :=
  (Z.card:ℝ) * b * fee (hits Z S) / hits Z S
def remn (Z : Bundle m) (b d : ℝ) (S T : Bundle m) : ℝ :=
  ((Z.card:ℝ)-1)/6 - solo Z b S - solo Z d T

lemma solo_cap {Z : Bundle m} (hn : 2 ≤ Z.card) (hu : Z.card ≤ 4)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1/3) (S) :
    solo Z b S ≤ ((Z.card:ℝ)-1)/6 := by
  let k := hits Z S
  have hk : k ≤ Z.card := card_le_card inter_subset_right
  have hn' : (2:ℝ) ≤ Z.card := by exact_mod_cast hn
  unfold solo
  by_cases hk' : k ≤ 2
  · have h : fee (hits Z S) = 0 := by change fee k = 0; unfold fee; omega
    rw [h,Nat.cast_zero,mul_zero,zero_div]
    linarith
  have h3 : 3 ≤ k := by omega
  apply le_trans (large_fee (N:=Z.card) hb h3 (hk.trans hu))
  have h4 : (3:ℝ) ≤ Z.card := by exact_mod_cast h3.trans hk
  linarith only [h4,mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg Z.card)]

lemma solo_equation (Z : Bundle m) (p : Price m) {b : ℝ} (hb : 0 < b) :
    (∑ S, ((S ∩ Z).card : ℝ) * (Z.card - (1:ℝ)) * solo Z b S * p S / b) =
      (Z.card:ℝ) * ((Z.card:ℝ)-1) * (∑ S, (fee (hits Z S):ℝ) * p S) := by
  rw [mul_sum]
  refine sum_congr rfl fun S _ => ?_
  change (hits Z S : ℝ) * _ * _ * _ / _ = _
  by_cases h : hits Z S = 0
  · simp [h,fee]
  have hn : (hits Z S:ℝ) ≠ 0 := by exact_mod_cast h
  unfold solo
  field_simp


lemma extra_bound (Z : Bundle m) (hn : 2 ≤ Z.card) (hu : Z.card ≤ 4)
    {b d : ℝ} (hb : 0 < b) (hd : 0 < d) (hbd : b + d ≤ 1/3) (S T) :
    (Z.card:ℝ) * ((Z.card:ℝ)-1) * (extra Z S T:ℝ) ≤
      (((S ∩ Z).card : ℝ) * (T ∩ Z).card - ((S ∩ Z) ∩ T).card) *
        remn Z b d S T / (b*d) := by
  have hi := card_inter_le_min Z S T
  have h1 : hits Z S ≤ Z.card := card_le_card inter_subset_right
  have h2 : hits Z T ≤ Z.card := card_le_card inter_subset_right
  have h3 : both Z S T ≤ hits Z S := hi.trans (min_le_left _ _)
  have h4 : both Z S T ≤ hits Z T := hi.trans (min_le_right _ _)
  have w : both Z S T ≤ hits Z S * hits Z T := by
    by_cases hz : hits Z T = 0
    · omega
    simpa using h3.trans (show hits Z S ≤ hits Z S * hits Z T by
      simpa using Nat.mul_le_mul_left (hits Z S) (show 1 ≤ hits Z T by omega))
  have ht := ordered_pairs (j:=quota Z S T) hn hu h1 h2 h3 h4 (card_add_le Z S T)
    (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) hb.le hd.le hbd
  rw [Nat.cast_sub w,Nat.cast_mul] at ht
  apply (le_div_iff₀ (mul_pos hb hd)).mpr
  change _ ≤ ((hits Z S:ℝ) * hits Z T - both Z S T) * _
  unfold remn solo extra
  linarith only [ht]
end
end HalfZone

open HalfZone Finset HalfMenus
set_option maxHeartbeats 2400000

theorem half_bundle_price_zone_bound
    {m : ℕ} (Z : Bundle m) (b d : ℝ) (p q : Price m)
    (hn : 2 ≤ Z.card) (hu : Z.card ≤ 4) (hb : 0 < b) (hd : 0 < d)
    (hbd : b + d ≤ 1/3)
    (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d) :
    (∑ S, (fee (hits Z S):ℝ) * p S) + (∑ T, (fee (hits Z T):ℝ) * q T) +
      (∑ S, ∑ T, (extra Z S T:ℝ) * (p S * q T)) ≤ ((Z.card:ℝ)-1)/6 := by
  have h2 : (2:ℝ) ≤ Z.card := by exact_mod_cast hn
  have h := half_bundle_price_zone_average Z b d (((Z.card:ℝ)-1)/6) p q
    (solo Z b) (solo Z d) (remn Z b d) hn hb hd hp hq hp' hq'
    (by linarith) (solo_cap hn hu hb.le (by linarith)) (solo_cap hn hu hd.le (by linarith))
    (by intro S T; unfold remn; linarith)
  rw [solo_equation Z p hb,solo_equation Z q hd] at h
  apply le_of_mul_le_mul_left _ (show 0 < (Z.card:ℝ) * ((Z.card:ℝ)-1) by
    exact mul_pos (by linarith) (by linarith))
  rw [mul_add,mul_add]
  apply le_trans _ h
  apply add_le_add le_rfl
  rw [mul_sum]
  refine sum_le_sum fun S _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun T _ => ?_
  have hi := mul_le_mul_of_nonneg_right (extra_bound Z hn hu hb hd hbd S T)
    (mul_nonneg (hp.1 S) (hq.1 T))
  simpa only [div_mul_eq_mul_div,mul_assoc] using hi

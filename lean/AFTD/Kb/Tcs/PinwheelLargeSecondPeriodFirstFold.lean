import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelTeamFoldPeriod

/-!
# pinwheel_large_second_period_first_fold

Topic: algorithms   Node: 7b6ec9d07213

Provenance: helper lemma. Structural reduction for OP-2742.

For positive a with x<a and a<b≤c≤d, if b≥15 and the four teams have density at least 139/120, folding the first team leaves the other three with density at least 13/12.
-/

namespace PinwheelFirstFold

def fold (a x p : ℕ) := (p*(a-x)+a-1)/a

lemma qpos {a x p : ℕ} (ha : 0 < a) (hx : x < a) (hp : 0 < p) :
    0 < fold a x p := by
  unfold fold
  have : 0 < a-x := by omega
  have hprod : 0 < p*(a-x) := Nat.mul_pos hp (by omega)
  have hnum : a ≤ p*(a-x)+a-1 := by omega
  exact Nat.div_pos hnum ha

lemma fold_ratio_bound {a x p b : ℕ} (ha : 0 < a) (hx : x < a)
    (hb : 0 < b) (hp : b ≤ p) :
    (fold a x p : ℝ) / p ≤ (1 - (x : ℝ)/a) + 1/b := by
  have hq : fold a x p * a ≤ p*(a-x)+a-1 := by
    exact Nat.div_mul_le_self _ _
  have hqR : (fold a x p : ℝ)*a ≤ (p : ℝ)*((a-x : ℕ) : ℝ)+a := by
    have hq' : fold a x p * a ≤ p*(a-x)+a := by omega
    exact_mod_cast hq'
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hpb : (b : ℝ) ≤ p := by exact_mod_cast hp
  have hxa : (x : ℝ) ≤ a := by exact_mod_cast (Nat.le_of_lt hx)
  rw [Nat.cast_sub (Nat.le_of_lt hx)] at hqR
  apply (div_le_iff₀ hpR).2
  have hbmul := mul_nonneg (le_of_lt hbR) (sub_nonneg.mpr hqR)
  have hamul := mul_nonneg (le_of_lt haR) (sub_nonneg.mpr hpb)
  have hcross : (fold a x p : ℝ)*a*b ≤ (p : ℝ)*(a-x)*b + (p : ℝ)*a := by nlinarith
  have ha0 : (a : ℝ) ≠ 0 := ne_of_gt haR
  have hb0 : (b : ℝ) ≠ 0 := ne_of_gt hbR
  field_simp
  nlinarith

lemma weighted {a x p b v : ℕ} (ha : 0 < a) (hx : x < a)
    (hb : 0 < b) (hp : b ≤ p) :
    (v : ℝ)/p ≤ ((1 - (x : ℝ)/a) + 1/b) * ((v : ℝ)/(fold a x p : ℝ)) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hqR : (0 : ℝ) < fold a x p := by exact_mod_cast qpos ha hx (by omega : 0 < p)
  have H := fold_ratio_bound ha hx hb hp
  have hv : (0 : ℝ) ≤ v := by positivity
  have hproduct := mul_nonneg hv (sub_nonneg.mpr H)
  have heq : (v : ℝ)/p = (fold a x p : ℝ)/p * ((v : ℝ)/(fold a x p : ℝ)) := by field_simp
  rw [heq]
  exact mul_le_mul_of_nonneg_right H (by positivity)

end PinwheelFirstFold

theorem pinwheel_large_second_period_first_fold (a b c d x y z w : ℕ)
    (ha : 0 < a) (hx : x < a) (hab : a < b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hb : 15 ≤ b)
    (hD : (139 : ℝ)/120 ≤ (x : ℝ)/a + (y : ℝ)/b + (z : ℝ)/c + (w : ℝ)/d) :
    (13 : ℝ)/12 ≤ (y : ℝ)/(pinwheel_team_fold_period a x b) +
      (z : ℝ)/(pinwheel_team_fold_period a x c) + (w : ℝ)/(pinwheel_team_fold_period a x d) := by
  have hb0 : 0 < b := by omega
  have h1 := PinwheelFirstFold.weighted (v:=y) ha hx hb0 (le_refl b)
  have h2 := PinwheelFirstFold.weighted (v:=z) ha hx hb0 hbc
  have h3 := PinwheelFirstFold.weighted (v:=w) ha hx hb0 (le_trans hbc hcd)
  change (y : ℝ)/b ≤ ((1-(x : ℝ)/a)+1/b) * ((y : ℝ)/(pinwheel_team_fold_period a x b)) at h1
  change (z : ℝ)/c ≤ ((1-(x : ℝ)/a)+1/b) * ((z : ℝ)/(pinwheel_team_fold_period a x c)) at h2
  change (w : ℝ)/d ≤ ((1-(x : ℝ)/a)+1/b) * ((w : ℝ)/(pinwheel_team_fold_period a x d)) at h3
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
  have hxle : (x : ℝ) ≤ a := by exact_mod_cast Nat.le_of_lt hx
  have hxb : (x : ℝ) / a ≤ 1 := (div_le_iff₀ haR).2 (by simpa using hxle)
  have hxnon : (0 : ℝ) ≤ (x : ℝ)/a := by positivity
  have hb_inv : (1 : ℝ)/b ≤ 1/15 := by
    apply (div_le_div_iff₀ hbR (by norm_num : (0 : ℝ)<15)).2
    have : (15 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have hypos : 0 ≤ (y : ℝ)/(pinwheel_team_fold_period a x b) := by positivity
  have hzpos : 0 ≤ (z : ℝ)/(pinwheel_team_fold_period a x c) := by positivity
  have hwpos : 0 ≤ (w : ℝ)/(pinwheel_team_fold_period a x d) := by positivity
  by_contra hnot
  have hh : (y : ℝ)/(pinwheel_team_fold_period a x b) +
      (z : ℝ)/(pinwheel_team_fold_period a x c) + (w : ℝ)/(pinwheel_team_fold_period a x d) < 13/12 := by push_neg at hnot; exact hnot
  have hR : 0 ≤ (1 - (x : ℝ)/a) + 1/b := by
    have : (0 : ℝ) ≤ 1/b := by positivity
    linarith
  have hm := mul_nonneg hR (sub_nonneg.mpr (le_of_lt hh))
  nlinarith

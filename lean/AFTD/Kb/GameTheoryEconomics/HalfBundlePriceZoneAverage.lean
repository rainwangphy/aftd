import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceBalancedPair
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact

/-!
# half_bundle_price_zone_average

Topic: fair_division   Node: 51ea7611833a

Provenance: helper lemma. Helper for the two exceptional menus price estimate for OP-4146. Recovered from the earlier IN-2954 scratch proof.

For a set Z of at least two goods and two lotteries with positive item bounds b,d, let A,B individually and A+B+C jointly be at most R ≥ 0. Average A over first-request incidences divided by b and B over second-request incidences divided by d, counted once per other good in Z. Add the independent average of C times the number of ordered distinct trace pairs divided by bd. The sum is at most R times the number of ordered distinct pairs in Z.
-/

open scoped Classical
set_option maxHeartbeats 2400000
noncomputable section
namespace HalfZone
open Finset

variable {m : ℕ}

def flag (S : Finset (Fin m)) (e : Fin m) : ℝ := if e ∈ S then 1 else 0

lemma flag_sum (Z S : Finset (Fin m)) :
    (∑ e ∈ Z, flag S e) = ((S ∩ Z).card : ℝ) := by
  unfold flag
  rw [← sum_filter, filter_mem_eq_inter, inter_comm Z S]
  simp

lemma distinct_sum (Z S T : Finset (Fin m)) :
    (∑ e ∈ Z, ∑ f ∈ Z.erase e, flag S e * flag T f) =
      ((S ∩ Z).card : ℝ) * (T ∩ Z).card - ((S ∩ Z) ∩ T).card := by
  have diag : (∑ e ∈ Z, flag S e * flag T e) = (((S ∩ Z) ∩ T).card : ℝ) := by
    have gate (e : Fin m) : flag S e * flag T e = if e ∈ S then flag T e else 0 := by
      by_cases he : e ∈ S <;> simp [flag, he]
    simp_rw [gate]
    rw [← sum_filter, filter_mem_eq_inter, inter_comm Z S, flag_sum, inter_comm T (S ∩ Z)]
  rw [← flag_sum Z S, ← flag_sum Z T, ← diag, eq_sub_iff_add_eq, ← sum_add_distrib, sum_mul]
  refine sum_congr rfl ?_
  intro e he
  rw [mul_sum]
  exact sum_erase_add Z (fun f => flag S e * flag T f) he

lemma first_sum (Z S : Finset (Fin m)) (_hZ : 2 ≤ Z.card) :
    (∑ e ∈ Z, ∑ _f ∈ Z.erase e, flag S e) =
      ((S ∩ Z).card : ℝ) * ((Z.card : ℝ) - 1) := by
  have zz : (S ∩ Z) ∩ Z = S ∩ Z := inter_eq_left.mpr inter_subset_right
  calc
    _ = ∑ e ∈ Z, ∑ f ∈ Z.erase e, flag S e * flag Z f := by
      refine sum_congr rfl fun e _ => sum_congr rfl fun f hf => ?_
      have hz : f ∈ Z := (mem_erase.mp hf).2
      simp [flag, hz]
    _ = _ := by rw [distinct_sum, inter_self, zz, mul_sub, mul_one]

lemma second_sum (Z T : Finset (Fin m)) (_hZ : 2 ≤ Z.card) :
    (∑ e ∈ Z, ∑ f ∈ Z.erase e, flag T f) =
      ((T ∩ Z).card : ℝ) * ((Z.card : ℝ) - 1) := by
  calc
    _ = ∑ e ∈ Z, ∑ f ∈ Z.erase e, flag Z e * flag T f := by
      refine sum_congr rfl fun e he => sum_congr rfl fun f _ => ?_
      simp [flag, he]
    _ = _ := by
      rw [distinct_sum, inter_self, inter_comm Z T, mul_sub, mul_one, mul_comm (Z.card : ℝ)]

lemma card_add_le (Z S T : Finset (Fin m)) :
    (S ∩ Z).card + (T ∩ Z).card ≤ Z.card + ((S ∩ Z) ∩ T).card := by
  have eq : (S ∩ Z) ∩ (T ∩ Z) = (S ∩ Z) ∩ T := by
    ext e
    simp only [mem_inter]
    tauto
  have sub : (S ∩ Z) ∪ (T ∩ Z) ⊆ Z := union_subset inter_subset_right inter_subset_right
  rw [← card_union_add_card_inter, eq]
  exact Nat.add_le_add_right (card_le_card sub) _

lemma card_inter_le_min (Z S T : Finset (Fin m)) :
    ((S ∩ Z) ∩ T).card ≤ min (S ∩ Z).card (T ∩ Z).card := by
  refine le_min (card_le_card inter_subset_left) (card_le_card ?_)
  intro e he
  obtain ⟨esz, et⟩ := mem_inter.mp he
  exact mem_inter.mpr ⟨et, (mem_inter.mp esz).2⟩

end HalfZone

end
noncomputable section
namespace HalfZone
open Finset HalfMenus
set_option maxHeartbeats 2400000
variable {m : ℕ} {p q : Price m} {b d : ℝ}
abbrev pairPay (m : ℕ) := Bundle m → Bundle m → ℝ

lemma subprob (a w : Price m) (r : ℝ)
    (hw : ∀ S, 0 ≤ w S) (hw' : ∑ S, w S ≤ 1)
    (ha : ∀ S, a S ≤ r) (hr : 0 ≤ r) :
    (∑ S, a S*w S) ≤ r := by
  calc
    _ ≤ ∑ S, r * w S := sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (ha S) (hw S)
    _ ≤ r := by rw [← mul_sum]; simpa using mul_le_mul_of_nonneg_left hw' hr

lemma marginal (A B : Price m) (C : pairPay m) (R : ℝ)
    (hp : ∀ S, 0 ≤ p S) (hq : ∀ T, 0 ≤ q T)
    (hp' : ∑ S, p S ≤ 1) (hq' : ∑ T, q T ≤ 1)
    (hr : 0 ≤ R) (ha : ∀ S, A S ≤ R) (hb : ∀ T, B T ≤ R)
    (hc : ∀ S T, A S + B T + C S T ≤ R) :
    (∑ S, A S * p S) + (∑ T, B T * q T) +
      (∑ S, ∑ T, C S T * (p S * q T)) ≤ R := by
  have head (S) : A S + (∑ T, C S T * q T) ≤ R - (∑ T, B T * q T) := by
    have h := subprob (fun T => B T + C S T) q (R-A S) hq hq'
      (fun T => by linarith only [hc S T]) (sub_nonneg.mpr (ha S))
    simp only [add_mul,sum_add_distrib] at h
    linarith only [h]
  have h := subprob (fun S => A S + ∑ T, C S T * q T) p _ hp hp' head
    (sub_nonneg.mpr (subprob B q R hq hq' hb hr))
  have hpq (S T) : C S T * q T * p S = C S T * (p S * q T) := by ring
  simp only [add_mul,sum_add_distrib,sum_mul,hpq] at h
  linarith only [h]

def seen (p : Price m) (b : ℝ) (e : Fin m) (S : Bundle m) := flag S e * p S / b

lemma seen_ok (hp : p ∈ Lottery ℝ (Bundle m)) (hb : 0 < b)
    (hl : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b) (e : Fin m) :
    (∀ S, 0 ≤ seen p b e S) ∧ (∑ S, seen p b e S) ≤ 1 := by
  refine ⟨fun S => div_nonneg (mul_nonneg ?_ (hp.1 S)) hb.le, ?_⟩
  · unfold flag
    split <;> norm_num
  simp only [seen,flag,ite_mul,one_mul,zero_mul,← sum_div]
  exact (div_le_one hb).mpr (hl e)
lemma first_identity (Z : Bundle m) (hz : 2 ≤ Z.card) (A p : Price m) (b : ℝ) :
    (∑ e ∈ Z, ∑ _f ∈ Z.erase e, ∑ S, A S * seen p b e S) =
      ∑ S, ((S ∩ Z).card : ℝ) * (Z.card - (1:ℝ)) * A S * p S / b := by
  conv_lhs =>
    arg 2; ext e; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have eq (e) : A S * seen p b e S = flag S e * A S * p S / b := by unfold seen; ring
  simp only [eq,← sum_div,← sum_mul]
  rw [first_sum Z S hz]

lemma second_identity (Z : Bundle m) (hz : 2 ≤ Z.card) (A p : Price m) (b : ℝ) :
    (∑ e ∈ Z, ∑ f ∈ Z.erase e, ∑ S, A S * seen p b f S) =
      ∑ S, ((S ∩ Z).card : ℝ) * (Z.card - (1:ℝ)) * A S * p S / b := by
  conv_lhs =>
    arg 2; ext e; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have eq (f) : A S * seen p b f S = flag S f * A S * p S / b := by unfold seen; ring
  simp only [eq,← sum_div,← sum_mul]
  rw [second_sum Z S hz]


lemma together_identity (Z : Bundle m) (C : pairPay m) (p q : Price m) (b d : ℝ) :
    (∑ e ∈ Z, ∑ f ∈ Z.erase e, ∑ S, ∑ T, C S T * (seen p b e S * seen q d f T)) =
      ∑ S, ∑ T, (((S ∩ Z).card : ℝ) * (T ∩ Z).card - ((S ∩ Z) ∩ T).card) *
        C S T * (p S * q T) / (b*d) := by
  conv_lhs =>
    arg 2; ext e; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  conv_lhs =>
    arg 2; ext e; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  have eq (e f) : C S T * (seen p b e S * seen q d f T) =
      (flag S e * flag T f) * C S T * (p S * q T) / (b*d) := by unfold seen; ring
  simp only [eq,← sum_div,← sum_mul]
  rw [distinct_sum Z S T]
end HalfZone
end

open Finset HalfMenus HalfZone
set_option maxHeartbeats 1800000

theorem half_bundle_price_zone_average
    {m : ℕ} (Z : Bundle m) (b d R : ℝ) (p q A B : Price m) (C : Bundle m → Bundle m → ℝ)
    (hn : 2 ≤ Z.card) (hb : 0 < b) (hd : 0 < d)
    (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d)
    (hr : 0 ≤ R) (ha : ∀ S, A S ≤ R) (hb' : ∀ T, B T ≤ R)
    (hc : ∀ S T, A S + B T + C S T ≤ R) :
    (∑ S, ((S ∩ Z).card : ℝ) * (Z.card - (1:ℝ)) * A S * p S / b) +
    (∑ T, ((T ∩ Z).card : ℝ) * (Z.card - (1:ℝ)) * B T * q T / d) +
    (∑ S, ∑ T, (((S ∩ Z).card : ℝ) * (T ∩ Z).card - ((S ∩ Z) ∩ T).card) *
        C S T * (p S * q T) / (b*d)) ≤ (Z.card:ℝ) * (Z.card - (1:ℝ)) * R := by
  rw [← first_identity Z hn,← second_identity Z hn,← together_identity Z]
  have ht : (Z.card : ℝ) * (Z.card - (1:ℝ)) * R = ∑ e ∈ Z, ∑ _f ∈ Z.erase e, R := by
    have h1 (e) (he : e ∈ Z) : (∑ _f ∈ Z.erase e, R) = ((Z.card:ℝ)-1)*R := by
      rw [sum_const, nsmul_eq_mul, card_erase_of_mem he, Nat.cast_sub (by omega), Nat.cast_one]
    rw [sum_congr (s₁:=Z) (s₂:=Z) rfl h1, sum_const, nsmul_eq_mul, mul_assoc]
  rw [ht,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun f _ => ?_
  exact marginal A B C R (seen_ok hp hb hp' e).1 (seen_ok hq hd hq' f).1
    (seen_ok hp hb hp' e).2 (seen_ok hq hd hq' f).2 hr ha hb' hc

import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePricePairInterpolation
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneException
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact

/-!
# half_bundle_price_moderate

Topic: fair_division   Node: 16ffa622134f

Provenance: helper lemma. Helper in the OP-4146 campaign on sharp conditional half-bundle lotteries, IN-2954.

Under the assumptions of half_bundle_price_two_exception_reserve, with b+d at most 27/50 and column capacity 1−b−d, the required price bound holds with multiplier six sevenths if b+d is at most two ninths or at least seven fifteenths, and five sixths otherwise.
-/

open Finset HalfReserve
set_option maxHeartbeats 1800000

lemma HalfScale.wider {b d : ℝ} (hbd : b+d ≤ 27/50) : HalfScale.permits b d (8/7) := by
  refine ⟨by norm_num,?_⟩
  intro x y z hx hy hz hr hc
  rcases le_or_gt (x+y) 1 with h|h
  · linarith
  have hx' : 0 ≤ x := by linarith
  have hy' : 0 ≤ y := by linarith
  have h1 : (x+y-27/50)*(x*y) ≤ (x+y)*z := by
    linarith only [mul_le_mul_of_nonneg_left hr hy',mul_le_mul_of_nonneg_left hc hx',
      mul_le_mul_of_nonneg_left hbd (mul_nonneg hx' hy')]
  have h2 : x+y-1 ≤ x*y := by nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  apply le_of_mul_le_mul_left _ (show 0 < x+y by linarith)
  linarith only [hx,hy,h1,mul_le_mul_of_nonneg_left h2 (show 0 ≤ x+y-27/50 by linarith),
    sq_nonneg (x+y-2)]

theorem half_bundle_price_moderate
    {n m : ℕ} (b d W : ℝ) (f x : Fin n → Fin m → ℝ)
    (p q g h u v : Finset (Fin m) → ℝ)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd' : b + d ≤ 27/50)
    (hf : ∀ i e, 0 ≤ f i e) (hx : ∀ i e, 0 ≤ x i e)
    (hr : ∀ i, (∑ e, x i e) ≤ 1)
    (hc : ∀ e, (∑ i, x i e) ≤ 1 - (b + d))
    (hp : p ∈ Lottery ℝ (Finset (Fin m))) (hq : q ∈ Lottery ℝ (Finset (Fin m)))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d)
    (hg : Monotone g) (hh : Monotone h) (hg0 : g ∅ = 0) (hh0 : h ∅ = 0)
    (hu : ∀ S, 0 ≤ u S) (hv : ∀ S, 0 ≤ v S)
    (hs : ∀ S A B, S ⊆ A ∪ B → u S ≤ g A ∨ u S ≤ g B)
    (ht : ∀ S A B, S ⊆ A ∪ B → v S ≤ h A ∨ v S ≤ h B)
    (hw : ∀ (a : Fin n → Option (Fin m)) (A B : Finset (Fin m)), Disjoint A B →
      (∀ i j e, a i = some e → a j = some e → i = j) →
      (∀ i e, e ∈ A ∪ B → a i ≠ some e) →
      (∑ i, (a i).elim 0 (f i)) + g A + h B ≤ W) :
    (if b + d ≤ 2/9 ∨ 7/15 ≤ b + d then (6/7 : ℝ) else 5/6) *
      ((∑ i, ∑ e, x i e * f i e) + (∑ S, u S * p S) + (∑ S, v S * q S)) ≤ W := by
  have cap : ∀ a A B, Disjoint A B → valid a → avoids a (A ∪ B) →
      score f a + g A + h B ≤ W := by
    intro a A B dis ha hav
    have he (i) : worth f i (a i) = (a i).elim 0 (f i) := by cases a i <;> rfl
    simpa only [score,he] using hw a A B dis ha hav
  have nn : 0 ≤ revenue f x := sum_nonneg fun i _ =>
    sum_nonneg fun e _ => mul_nonneg (hx i e) (hf i e)
  have prod := mul_nonneg (add_nonneg hb hd) (sq_nonneg (b-d))
  change (if b+d ≤ 2/9 ∨ 7/15 ≤ b+d then (6/7 : ℝ) else 5/6) *
    (revenue f x + (∑ S, u S * p S) + (∑ S, v S * q S)) ≤ W
  rcases le_or_gt (b+d) (1/2) with hbd|hbd
  case inr =>
    have far : 7/15 ≤ b+d := by linarith
    rw [if_pos (Or.inr far)]
    have hb2 : b+d-1/6 ≤ 7/6 - (b+d) := by linarith
    have hx' : b+d-1/6 ≤ b+d-8/7*(2*b*d) := by
      nlinarith only [sq_nonneg (b-d),mul_self_le_mul_self (add_nonneg hb hd) hbd']
    have hpay := half_bundle_price_pair_interpolation b d W 1 (b+d-1/6) (8/7) f x p q g h u v
      hb hd (HalfScale.wider hbd') (by norm_num) le_rfl hx' hb2 hf hx hr
      (fun e => by linarith only [hc e,hbd]) hp hq hp' hq' hg hh hg0 hh0 hs ht cap
    linarith only [hpay]
  have pos : 0 < 1 - (b+d) := by linarith only [hbd]
  let t := (b+d) / (1 - (b+d))
  have tn : 0 ≤ t := div_nonneg (add_nonneg hb hd) pos.le
  have tu : t ≤ 1 := (div_le_iff₀ pos).mpr (by linarith only [hbd])
  have te : t * (1 - (b+d)) = b+d := div_mul_cancel₀ _ pos.ne'
  have cols (e) : (1+t) * (∑ i, x i e) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (hc e) (add_nonneg zero_le_one tn)).trans
    linarith only [te]
  have pay (K : ℝ) (hk : HalfScale.permits b d K) :
      (7/6 - (b+d) + t*(b+d-K*(2*b*d))) * revenue f x +
        (∑ S, u S * p S) + (∑ S, v S * q S) ≤ 7/6 * W := by
    have hl : b+d-K*(2*b*d) ≤ 7/6 - (b+d) := by
      have hn : 0 ≤ K*(2*b*d) := mul_nonneg hk.1 (by positivity)
      linarith only [hbd,hn]
    exact half_bundle_price_pair_interpolation b d W t _ K f x p q g h u v
      hb hd hk tn tu le_rfl hl hf hx hr cols hp hq hp' hq' hg hh hg0 hh0 hs ht cap
  by_cases small : b+d ≤ 2/9
  · rw [if_pos (Or.inl small)]
    have hk : HalfScale.permits b d 1 := HalfScale.unit hb hd (by
      rcases le_or_gt b (1/6) with h|h
      · exact Or.inl h
      · exact Or.inr (by linarith only [small,h]))
    have coeff : 1 ≤ 7/6 - (b+d) + t*(b+d-1*(2*b*d)) := by
      apply le_of_mul_le_mul_right _ pos
      rw [add_mul, mul_right_comm t _ (1-(b+d)), te]
      linarith only [prod,small,sq_nonneg (b+d-2/9),
        mul_nonneg (sub_nonneg.mpr small) (sq_nonneg (b+d))]
    linarith only [pay 1 hk, mul_le_mul_of_nonneg_right coeff nn]
  by_cases far : 7/15 ≤ b+d
  · rw [if_pos (Or.inr far)]
    have coeff : 1 ≤ 7/6 - (b+d) + t*(b+d-10/9*(2*b*d)) := by
      apply le_of_mul_le_mul_right _ pos
      rw [add_mul, mul_right_comm t _ (1-(b+d)), te]
      linarith only [prod,far,sq_nonneg (b+d-7/15),
        mul_nonneg (sub_nonneg.mpr hbd) (sq_nonneg (b+d-7/15))]
    linarith only [pay (10/9) (HalfScale.halves hbd),mul_le_mul_of_nonneg_right coeff nn]
  · rw [if_neg (not_or.mpr ⟨small,far⟩)]
    have bound : revenue f x ≤ W := by
      obtain ⟨a,ha,he⟩ := round_pay f x hx hr (fun e => by
        linarith only [hc e,hb,hd])
      have hcap := cap a ∅ ∅ (by simp) ha (by simp [avoids])
      rw [hg0,hh0,add_zero,add_zero] at hcap
      exact he.trans hcap
    have coeff : 29/30 ≤ 7/6 - (b+d) + t*(b+d-10/9*(2*b*d)) := by
      apply le_of_mul_le_mul_right _ pos
      rw [add_mul, mul_right_comm t _ (1-(b+d)), te]
      linarith only [prod, sq_nonneg (b+d-1/3), sq_nonneg (b+d-1/3-1/50),
        mul_nonneg (sub_nonneg.mpr hbd) (sq_nonneg (b+d-1/3))]
    linarith only [pay (10/9) (HalfScale.halves hbd),
      mul_le_mul_of_nonneg_right coeff nn,bound]

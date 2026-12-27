import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceTransportDual
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceComponents
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceTrackCover
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceLaminarReserve
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneException
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceForestDecomposition
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceTrackLabels

/-!
# half_bundle_price_full_third

Topic: fair_division   Node: 7f2d3d19641c

Provenance: helper lemma. Helper in the OP-4146 campaign on sharp conditional half-bundle lotteries, IN-2954.

For a nonnegative transport with row sums three and column sums two, take one third of its revenue at nonnegative prices. Add expected prices of two menus with positive individual bounds summing to at most one third, the two-set cover property and zero allocation price for the empty set. This is at most seven sixths of a bound on disjoint grants with any avoiding matching.
-/

open Finset HalfTree HalfForest HalfMenus HalfReserve HalfTrace
set_option maxHeartbeats 2000000

theorem half_bundle_price_full_third
    {n m : ℕ} (b d W : ℝ) (f x : Fin n → Fin m → ℝ) (p q g h u v : Price m)
    (hb : 0 < b) (hd : 0 < d) (hbd : b + d ≤ 1/3)
    (hf : ∀ i j, 0 ≤ f i j) (hx : ∀ i j, 0 ≤ x i j)
    (hr : ∀ i, ∑ j, x i j = 3) (hc : ∀ j, ∑ i, x i j = 2)
    (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d)
    (hg0 : g ∅ = 0) (hh0 : h ∅ = 0)
    (hs : ∀ S, under g (u S) S) (ht : ∀ T, under h (v T) T)
    (hw : ∀ a A B, Disjoint A B → valid a → avoids a (A ∪ B) →
      score f a + g A + h B ≤ W) :
    6/7 * (revenue f x / 3 + (∑ S, u S * p S) + (∑ S, v S * q S)) ≤ W := by
  obtain ⟨y,α,β,hy,hrow,hcol,hrev,hcost,heq,hy',hp0⟩ :=
    half_bundle_price_transport_dual f x hx hr hc
  obtain ⟨L,hcov,leg,hbill⟩ := half_bundle_price_components y hrow hcol hy' hp0 β
  have legal' (t) (ht' : t ∈ L) : legal (fun i e => α i + β e = f i e) t := by
    have h := leg _ ht'
    cases t <;> simp only [legal] at h ⊢
    · exact ⟨(heq _ _ h.1).symm,(heq _ _ h.2).symm⟩
    · exact ⟨(heq _ _ h.1).symm,(heq _ _ h.2.1).symm,(heq _ _ h.2.2.1).symm,(heq _ _ h.2.2.2).symm⟩
    exact ⟨(heq _ _ h.1).symm,(heq _ _ h.2.1).symm,(heq _ _ h.2.2.1).symm,
      (heq _ _ h.2.2.2.1).symm,(heq _ _ h.2.2.2.2.1).symm,(heq _ _ h.2.2.2.2.2).symm⟩
  obtain ⟨F,c,w,M,hF,hz,hc',hw',hpay,hmatch⟩ := half_bundle_price_track_cover f α β L
    hcov (fun i j => (hf i j).trans (hcost i j)) legal' hbill
  refine half_bundle_price_laminar_reserve b d M W _ p q g h u v F c w hb hd hbd
    hp hq hp' hq' hg0 hh0 hs ht hF hz hc' hw' ?_ ?_
  · have hmax : revenue f y = (∑ i, 3*α i) + ∑ j, 2*β j := by
      rw [← HalfSupply.accounting y ⟨hy,hrow,hcol⟩ α β]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rcases (hy i j).eq_or_lt with hz|hz
      · simp [← hz]
      rw [heq i j hz]
    rw [← mul_sum,← mul_sum] at hmax
    change revenue f x ≤ revenue f y at hrev
    linarith only [hmax,hrev,hpay,mul_le_mul_of_nonneg_right hbd (sum_nonneg (s:=univ) (fun e _ => hw' e))]
  intro A B hdis
  obtain ⟨a,ha,hav,hprice⟩ := hmatch (A ∪ B)
  exact le_trans (add_le_add (add_le_add hprice le_rfl) le_rfl) (hw _ _ _ hdis ha hav)

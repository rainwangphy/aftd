import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceThirds
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExceptionsBalanced
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneException
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# half_bundle_lottery_two_exceptions_thirds

Topic: fair_division   Node: e9d40e81e83c

Provenance: original. Related work: OP-4146, the sharp obstruction occurs at background load two thirds. The two-menu case extends half_bundle_lottery_two_exceptions_balanced to that load for combined menu load at most one third. Compare the unconditional share guarantee in arXiv:2612.31277, Lemma 3.1.

Given n agents and m goods, take distinct agents j and k with positive bounds b and d summing to at most one third. All agents have nonnegative monotone subadditive real valuations and prescribed probability distributions on bundles. For each good the probabilities of requesting it for j and k are at most b and d respectively, while their sum over all other agents is at most two thirds. For every other agent, every nonempty positive-probability request contains an item worth at least half its value. Then half_bundle_lottery v p (6/7) holds. There is a finite joint lottery preserving the prescribed distributions exactly and allocating pairwise disjoint subsets of requests in each outcome. For every agent and every bundle the probability of requesting that bundle and receiving at least half its value is at least 6/7 times the prescribed probability of the bundle.
-/

open Finset HalfMenus HalfReserve
set_option maxHeartbeats 2400000

theorem half_bundle_lottery_two_exceptions_thirds
    {n m : ℕ} (j k : Fin n) (hjk : j ≠ k) (b d : ℝ) (v p : Fin n → Finset (Fin m) → ℝ)
    (hb : 0 < b) (hd : 0 < d) (hbd : b+d ≤ 1/3)
    (hv : ∀ i, is_monotone_valuation (v i) ∧ ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (hp : ∀ i, p i ∈ Lottery ℝ (Finset (Fin m)))
    (hj : ∀ e, (∑ S, if e ∈ S then p j S else 0) ≤ b)
    (hk : ∀ e, (∑ S, if e ∈ S then p k S else 0) ≤ d)
    (hr : ∀ e, (∑ i : {i // i ≠ j ∧ i ≠ k}, ∑ S, if e ∈ S then p i.val S else 0) ≤ 2/3)
    (hs : ∀ i, i ≠ j → i ≠ k → ∀ S, 0 < p i S → S ≠ ∅ → ∃ e ∈ S, v i S ≤ 2 * v i {e}) :
    half_bundle_lottery v p (6/7) := by
  classical
  have hc : (0:ℝ) ≤ 6/7 := by norm_num
  refine HalfMenus.access v p (fun i => (hv i).1) hp (6/7) hc (by norm_num) ?_
  intro w
  let F (i : Fin n) := gain (v i) (w i)
  let G (i : Fin n) := uplift (v i) (p i) (w i)
  let f (i : {i // i ≠ j ∧ i ≠ k}) (e : Fin m) := F i.val {e}
  have F0 (i) : F i ∅ = 0 := by simp [F,gain]
  choose x hx hx1 hx2 hx3 using fun i : {i // i ≠ j ∧ i ≠ k} =>
    atomize (hv i.val).1 (hp i.val) (hs i.val i.property.1 i.property.2) (w i.val)
  have hxc (e : Fin m) : (∑ i, x i e) ≤ 2/3 :=
    (sum_le_sum (fun i _ => hx2 i e)).trans (hr e)
  let D := univ.filter fun X : Fin n → Bundle m =>
    ∀ i l, i ≠ l → Disjoint (X i) (X l)
  have hD : D.Nonempty := ⟨fun _ => ∅,by simp [D]⟩
  obtain ⟨X,hX,hmax⟩ := exists_max_image D (fun X => ∑ i, F i (X i)) hD
  let W := ∑ i, F i (X i)
  have hw (a : {i // i ≠ j ∧ i ≠ k} → Option (Fin m)) (A B : Bundle m)
      (hab : Disjoint A B) (ha : valid a) (ht : avoids a (A ∪ B)) :
      score f a + F j A + F k B ≤ W := by
    obtain ⟨Y,hY,he⟩ := HalfPairBridge.realize_pair hjk F F0 a A B hab ha ht
    exact he.le.trans (hmax Y (mem_filter.mpr ⟨mem_univ _,hY⟩))
  have h := half_bundle_price_thirds b d W f x (p j) (p k) (F j) (F k) (G j) (G k)
    hb hd hbd (fun i e => gain_nn (hv i.val).1 _ _) hx hx1 hxc (hp j) (hp k) hj hk
    (F0 j) (F0 k) (uplift_cover (hv j).1 (hv j).2 _ _)
    (uplift_cover (hv k).1 (hv k).2 _ _) hw
  refine ⟨X,(mem_filter.mp hX).2,le_trans (mul_le_mul_of_nonneg_left ?_ hc) h⟩
  change (∑ i, ∑ S, G i S * p i S) ≤ _
  rw [HalfPairBridge.pair_split hjk (fun i => ∑ S, G i S * p i S)]
  exact add_le_add (add_le_add (sum_le_sum (fun i _ => hx3 i)) le_rfl) le_rfl

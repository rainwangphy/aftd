import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceMiddle
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExceptionsInterpolation
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExceptionsBalanced
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneException
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# half_bundle_lottery_two_exceptions_middle

Topic: fair_division   Node: 59bfc13d8b61

Provenance: original. Related work: OP-4146, extension of half_bundle_lottery_two_exceptions_thirds to full residual column capacity. The motivating arXiv:2612.31277, Lemma 3.1, gives an unconditional share guarantee.

For finite sets of agents and goods, let j,k be distinct agents with positive bounds b,d whose sum is between 1/3 and 27/50. Valuations are nonnegative monotone subadditive. Each agent has a prescribed distribution on bundles. On every good the request probabilities of j,k are at most b,d respectively and the sum of request probabilities of all others is at most 1−b−d. Every other agent can attain at least half the value of each positive-mass nonempty request with one item of that request. Then a joint lottery preserves all request distributions and assigns pairwise disjoint subsets of the requests, attaining at least half value with probability at least 6/7 conditional on every positive-mass request of each agent.
-/

open Finset HalfMenus HalfReserve

set_option maxHeartbeats 3000000

theorem half_bundle_lottery_two_exceptions_middle
    {n m : ℕ} (j k : Fin n) (hjk : j ≠ k) (b d : ℝ) (v p : Fin n → Finset (Fin m) → ℝ)
    (hb : 0 < b) (hd : 0 < d) (lo : 1/3 ≤ b+d) (up : b+d ≤ 27/50)
    (hv : ∀ i, is_monotone_valuation (v i) ∧ ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (hp : ∀ i, p i ∈ Lottery ℝ (Finset (Fin m)))
    (hj : ∀ e, (∑ S, if e ∈ S then p j S else 0) ≤ b)
    (hk : ∀ e, (∑ S, if e ∈ S then p k S else 0) ≤ d)
    (hr : ∀ e, (∑ i : {i // i ≠ j ∧ i ≠ k}, ∑ S, if e ∈ S then p i.val S else 0) ≤
      1 - (b+d))
    (hs : ∀ i, i ≠ j → i ≠ k → ∀ S, 0 < p i S → S ≠ ∅ → ∃ e ∈ S, v i S ≤ 2 * v i {e}) :
    half_bundle_lottery v p (6/7) := by
  classical
  rcases le_total (7/15) (b+d) with large|small
  · have h := half_bundle_lottery_two_exceptions_interpolation j k hjk b d v p hb.le hd.le up
      hv hp hj hk hr hs
    rw [if_pos (Or.inr large)] at h
    exact h
  let c : ℝ := 6/7
  have hc : 0 ≤ c := by norm_num [c]
  have hc' : c ≤ 1 := by norm_num [c]
  refine HalfMenus.access v p (fun i => (hv i).1) hp c hc hc' ?_
  intro w
  let F (i : Fin n) := gain (v i) (w i)
  let G (i : Fin n) := uplift (v i) (p i) (w i)
  let I := {i : Fin n // i ≠ j ∧ i ≠ k}
  let f (i : I) (e : Fin m) := F i.val {e}
  have F0 (i) : F i ∅ = 0 := by simp [F,gain]
  have Gnn (i S) : 0 ≤ G i S := by
    unfold G uplift
    split
    · exact le_max_right _ _
    · exact le_rfl
  have hmono (i) : Monotone (F i) := by
    intro A B h
    unfold F gain
    refine sub_le_sub ?_ (le_refl _)
    obtain ⟨S,z,hz,he⟩ := attain (v i) (w i) A
    rw [← he]
    cases z
    · refine le_trans ?_ (at_most (v i) (w i) B S)
      unfold HalfMenus.val
      split
      · exact le_max_left _ _
      exact le_rfl
    exact paid (v i) (w i) B S (le_trans (hz rfl) (mul_le_mul_of_nonneg_left
      ((hv i).1.2 _ _ (inter_subset_inter (Subset.refl _) h)) (by norm_num)))
  choose x hx hx1 hx2 hx3 using fun i : I =>
    atomize (hv i.val).1 (hp i.val) (hs i.val i.property.1 i.property.2) (w i.val)
  let σ : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have hxc (e : Fin m) : (∑ i, x (σ i) e) ≤ 1 - (b+d) := by
    calc
      _ = ∑ i : I, x i e := Fintype.sum_equiv σ _ _ (fun _ => rfl)
      _ ≤ _ := (sum_le_sum (fun i _ => hx2 i e)).trans (hr e)
  let D := univ.filter fun X : Fin n → Bundle m =>
    ∀ i l, i ≠ l → Disjoint (X i) (X l)
  have hD : D.Nonempty := ⟨fun _ => ∅,by simp [D]⟩
  obtain ⟨X,hX,hmax⟩ := exists_max_image D (fun X => ∑ i, F i (X i)) hD
  let W := ∑ i, F i (X i)
  have hw (a : Fin (Fintype.card I) → Option (Fin m)) (A B : Bundle m)
      (hab : Disjoint A B) (ha : valid a) (ht : avoids a (A ∪ B)) :
      (∑ i, (a i).elim 0 (f (σ i))) + F j A + F k B ≤ W := by
    let a' (i : I) := a (σ.symm i)
    have ha' : valid a' := fun i l e hi hl =>
      σ.symm.injective (ha (σ.symm i) (σ.symm l) e hi hl)
    have ht' : avoids a' (A ∪ B) := fun i e => ht (σ.symm i) e
    obtain ⟨Y,hY,he⟩ := HalfPairBridge.realize_pair hjk F F0 a' A B hab ha' ht'
    have heq : (∑ i, (a i).elim 0 (f (σ i))) = score f a' := by
      unfold score
      refine Fintype.sum_equiv σ _ _ (fun i => ?_)
      simp only [a',Equiv.symm_apply_apply]
      cases a i <;> rfl
    rw [heq]
    exact he.le.trans (hmax Y (mem_filter.mpr ⟨mem_univ _,hY⟩))
  have h := half_bundle_price_middle b d W (fun i => f (σ i)) (fun i => x (σ i))
    (p j) (p k) (F j) (F k) (G j) (G k)
    hb hd lo small (fun i e => gain_nn (hv (σ i).val).1 _ _)
    (fun i => hx (σ i)) (fun i => hx1 (σ i)) hxc (hp j) (hp k) hj hk
    (hmono j) (hmono k) (F0 j) (F0 k) (Gnn j) (Gnn k)
    (uplift_cover (hv j).1 (hv j).2 _ _) (uplift_cover (hv k).1 (hv k).2 _ _) hw
  refine ⟨X,(mem_filter.mp hX).2,le_trans (mul_le_mul_of_nonneg_left ?_ hc) h⟩
  change (∑ i, ∑ S, G i S * p i S) ≤ _
  rw [HalfPairBridge.pair_split hjk (fun i => ∑ S, G i S * p i S)]
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  calc
    _ ≤ ∑ i : I, ∑ e, x i e * f i e := sum_le_sum (fun i _ => hx3 i)
    _ = ∑ i, ∑ e, x (σ i) e * f (σ i) e := by
      symm
      exact Fintype.sum_equiv σ _ _ (fun _ => rfl)

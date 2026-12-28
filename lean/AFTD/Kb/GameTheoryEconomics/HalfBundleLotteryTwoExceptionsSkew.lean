import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceSkew
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExceptionsLow
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExceptionsBalanced
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneException
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.Lottery

/-!
# half_bundle_lottery_two_exceptions_skew

Topic: fair_division   Node: 1e2436e06487

Provenance: original. Related work: OP-4146. Completes the skew bounds in wider.md at full residual load, extending the range of half_bundle_lottery_two_exceptions_low. The share threshold in arXiv:2612.31277, Lemma 3.1 is unconditional.

For any finite number n of agents and m of goods choose distinct agents j,k and nonnegative real bounds b,d with b+d ≤ 1. Assume either min(b,d) ≤ 1/6 and 10bd ≤ 1−min(b,d), or 12bd ≤ 1 and (12(b+d)+1)t−t² ≤ 14 for every real t ≥ 1 with bt ≤ 1 and dt ≤ 1. Every valuation on sets of goods is nonnegative, monotone and subadditive. Each agent has a probability distribution on requests. For every good, its respective request probabilities for j and k are at most b and d, and the sum of its request probabilities over all other agents is at most 1−b−d. For each other agent every nonempty request of positive probability contains a singleton worth at least half the request value. Then there is a finite joint lottery preserving all request distributions and giving disjoint subbundles of the requests. For each agent and each request of positive probability, the conditional probability of receiving at least half its value is at least 6/7.
-/

open Finset HalfMenus HalfReserve
set_option maxHeartbeats 2500000

theorem half_bundle_lottery_two_exceptions_skew
    {n m : ℕ} (j k : Fin n) (hjk : j ≠ k) (b d : ℝ) (v p : Fin n → Finset (Fin m) → ℝ)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (total : b+d ≤ 1)
    (good : (min b d ≤ 1/6 ∧ 10*b*d ≤ 1-min b d) ∨
      (12*b*d ≤ 1 ∧ ∀ t : ℝ, 1 ≤ t → b*t ≤ 1 → d*t ≤ 1 → (12*(b+d)+1)*t - t^2 ≤ 14))
    (hv : ∀ i, is_monotone_valuation (v i) ∧ ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (hp : ∀ i, p i ∈ Lottery ℝ (Finset (Fin m)))
    (hj : ∀ e, (∑ S, if e ∈ S then p j S else 0) ≤ b)
    (hk : ∀ e, (∑ S, if e ∈ S then p k S else 0) ≤ d)
    (hr : ∀ e, (∑ i : {i // i ≠ j ∧ i ≠ k}, ∑ S, if e ∈ S then p i.val S else 0) ≤
      1 - (b+d))
    (hs : ∀ i, i ≠ j → i ≠ k → ∀ S, 0 < p i S → S ≠ ∅ → ∃ e ∈ S, v i S ≤ 2 * v i {e}) :
    half_bundle_lottery v p (6/7) := by
  classical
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
  have h := half_bundle_price_skew b d W (fun i => f (σ i)) (fun i => x (σ i))
    (p j) (p k) (F j) (F k) (G j) (G k)
    hb hd total good (fun i e => gain_nn (hv (σ i).val).1 _ _)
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

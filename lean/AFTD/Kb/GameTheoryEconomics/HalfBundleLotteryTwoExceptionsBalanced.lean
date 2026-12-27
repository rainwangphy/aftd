import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceBalancedPair
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneException
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.Lottery

/-!
# half_bundle_lottery_two_exceptions_balanced

Topic: fair_division   Node: a16ab18a608e

Provenance: original. Related work: OP-4146. Compare arXiv:2612.31277 Lemma 3.1 and Appendix A for unconditional guarantees and half_bundle_lottery_one_exception_sharp for a single unrestricted menu. This is the balanced capacity case of half_bundle_price_two_exception_reserve, motivated by experiment 81704.

For any natural numbers n,m, two distinct designated agents j,k among n agents, and nonnegative reals b,d with b+d ≤ 1/2, suppose the following. Every valuation on bundles of m goods has nonnegative value at the empty set, is monotone under inclusion, and is subadditive under union. Each agent has a prescribed probability distribution on all bundles, belonging to Lottery ℝ. For each good the total probability of requests containing it is at most b under j's distribution and at most d under k's. For each good the sum over all remaining agents of their probabilities of requesting a bundle containing the good is at most 1/2. For each agent other than j,k, every nonempty request with positive probability contains some single good worth at least half the request value to that agent. Then half_bundle_lottery v p (6/7) holds, preserving every request distribution and achieving half value with conditional probability at least 6/7 for each supported request.
-/

open Finset HalfMenus HalfReserve

namespace HalfPairBridge

variable {n m : ℕ} {j k : Fin n}

lemma pair_split (hjk : j ≠ k) (f : Fin n → ℝ) :
    (∑ i, f i) = (∑ i : {i // i ≠ j ∧ i ≠ k}, f i.val) + f j + f k := by
  rw [← Finset.sum_erase_add univ f (mem_univ k),
    ← Finset.sum_erase_add (univ.erase k) f (mem_erase.mpr ⟨hjk,mem_univ j⟩),
    Finset.sum_subtype (p := fun i => i ≠ j ∧ i ≠ k)
      (s := (univ.erase k).erase j) (by intro i; simp)]

set_option maxHeartbeats 2000000 in
lemma realize_pair (hjk : j ≠ k) (F : Fin n → Price m)
    (h0 : ∀ i, F i ∅ = 0)
    (a : {i // i ≠ j ∧ i ≠ k} → Option (Fin m)) (A B : Bundle m)
    (hab : Disjoint A B) (ha : valid a) (ht : avoids a (A ∪ B)) :
    ∃ X : Fin n → Bundle m, (∀ i l, i ≠ l → Disjoint (X i) (X l)) ∧
      score (fun i : {i // i ≠ j ∧ i ≠ k} => fun e => F i.val {e}) a + F j A + F k B =
        ∑ i, F i (X i) := by
  let X (i : Fin n) : Bundle m :=
    if h : i ≠ j ∧ i ≠ k then bundle (a ⟨i,h⟩) else if i = j then A else B
  have hj : X j = A := by simp [X]
  have hk : X k = B := by simp [X,Ne.symm hjk]
  have hi (i : {i // i ≠ j ∧ i ≠ k}) : X i.val = bundle (a i) := by
    simp [X,i.property.1,i.property.2]
  have hmem (i : {i // i ≠ j ∧ i ≠ k}) (e : Fin m) (he : e ∈ X i.val) :
      a i = some e := by
    rw [hi] at he
    cases h : a i with
    | none => simp [h,bundle] at he
    | some d =>
      have hed : e = d := by simpa [h,bundle] using he
      rw [hed]
  have dj (i : Fin n) (h : i ≠ j) : Disjoint (X i) (X j) := by
    by_cases e : i = k
    · rw [e,hk,hj]
      exact hab.symm
    rw [hj,disjoint_left]
    exact fun z h1 h2 => ht ⟨i,h,e⟩ z (mem_union.mpr (Or.inl h2)) (hmem ⟨i,h,e⟩ z h1)
  have dk (i : Fin n) (h : i ≠ k) : Disjoint (X i) (X k) := by
    by_cases e : i = j
    · rw [e,hj,hk]
      exact hab
    rw [hk,disjoint_left]
    exact fun z h1 h2 => ht ⟨i,e,h⟩ z (mem_union.mpr (Or.inr h2)) (hmem ⟨i,e,h⟩ z h1)
  refine ⟨X,?_,?_⟩
  · intro i l h
    by_cases h1 : i = j
    · subst i; exact (dj l (Ne.symm h)).symm
    by_cases h2 : l = j
    · subst l; exact dj i h
    by_cases h3 : i = k
    · subst i; exact (dk l (Ne.symm h)).symm
    by_cases h4 : l = k
    · subst l; exact dk i h
    rw [disjoint_left]
    intro e he he'
    exact h (congrArg Subtype.val (ha ⟨i,h1,h3⟩ ⟨l,h2,h4⟩ e
      (hmem ⟨i,h1,h3⟩ e he) (hmem ⟨l,h2,h4⟩ e he')))
  · rw [pair_split hjk (fun i => F i (X i)),hj,hk]
    apply congrArg (fun z => z + F j A + F k B)
    unfold score
    refine sum_congr rfl fun i _ => ?_
    rw [hi]
    cases a i <;> simp [worth,bundle,h0]

end HalfPairBridge

set_option maxHeartbeats 2400000 in
theorem half_bundle_lottery_two_exceptions_balanced
    {n m : ℕ} (j k : Fin n) (hjk : j ≠ k) (b d : ℝ) (v p : Fin n → Finset (Fin m) → ℝ)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : b+d ≤ 1/2)
    (hv : ∀ i, is_monotone_valuation (v i) ∧ ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (hp : ∀ i, p i ∈ Lottery ℝ (Finset (Fin m)))
    (hj : ∀ e, (∑ S, if e ∈ S then p j S else 0) ≤ b)
    (hk : ∀ e, (∑ S, if e ∈ S then p k S else 0) ≤ d)
    (hr : ∀ e, (∑ i : {i // i ≠ j ∧ i ≠ k}, ∑ S, if e ∈ S then p i.val S else 0) ≤ 1/2)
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
  choose x hx hx1 hx2 hx3 using fun i : {i // i ≠ j ∧ i ≠ k} =>
    atomize (hv i.val).1 (hp i.val) (hs i.val i.property.1 i.property.2) (w i.val)
  have hxc (e : Fin m) : (∑ i, x i e) ≤ 1/2 :=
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
  have h := half_bundle_price_balanced_pair b d W f x (p j) (p k) (F j) (F k) (G j) (G k)
    hb hd hbd (fun i e => gain_nn (hv i.val).1 _ _) hx hx1 hxc (hp j) (hp k) hj hk
    (hmono j) (hmono k) (F0 j) (F0 k) (uplift_cover (hv j).1 (hv j).2 _ _)
    (uplift_cover (hv k).1 (hv k).2 _ _) hw
  refine ⟨X,(mem_filter.mp hX).2,le_trans (mul_le_mul_of_nonneg_left ?_ hc) h⟩
  change (∑ i, ∑ S, G i S * p i S) ≤ _
  rw [HalfPairBridge.pair_split hjk (fun i => ∑ S, G i S * p i S)]
  exact add_le_add (add_le_add (sum_le_sum (fun i _ => hx3 i)) le_rfl) le_rfl

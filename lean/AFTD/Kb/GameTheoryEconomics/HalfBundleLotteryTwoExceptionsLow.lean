import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceQuarters
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceModerate
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceMiddle
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneExceptionSharp
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExceptionsMiddle
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExceptionsBalanced
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneException
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.Lottery

/-!
# half_bundle_lottery_two_exceptions_low

Topic: fair_division   Node: c1d63c163e25

Provenance: original. Related work: OP-4146. Extends half_bundle_lottery_two_exceptions_interpolation and half_bundle_lottery_two_exceptions_middle. Compare arXiv:2612.31277, Lemma 3.1 on an unconditional share threshold.

For any finite number n of agents and m of goods, let j and k be two distinct agents with nonnegative real bounds b,d whose sum is at most 27/50. Valuations on sets of goods are nonnegative, monotone and subadditive. Every agent has a prescribed probability distribution on requests. For every good the respective probabilities that j and k request it are at most b and d, and the sum of request probabilities over all other agents is at most 1−b−d. For every other agent each nonempty request of positive probability contains a singleton worth at least half the request value. Then there is a finite joint lottery preserving all request distributions and giving disjoint subbundles of the requests. For each agent and each request of positive probability the conditional probability of receiving at least half the request value is at least 6/7.
-/

open Finset HalfMenus HalfReserve
set_option maxHeartbeats 2500000

lemma HalfSix.zero_menu {m : ℕ} {p u g : Price m} (hp : p ∈ Lottery ℝ (Bundle m))
    (h0 : g ∅ = 0) (hu : ∀ S, 0 ≤ u S) (hs : ∀ S, under g (u S) S)
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ 0) :
    ∑ S, u S*p S = 0 := by
  refine sum_eq_zero fun S _ => ?_
  rcases S.eq_empty_or_nonempty with rfl|⟨e,he⟩
  · have h : u ∅ ≤ g ∅ := or_self_iff.mp (hs ∅ ∅ ∅ (by simp))
    rw [show u ∅ = 0 by linarith only [hu ∅,h,h0],zero_mul]
  have hh := single_le_sum (f:=fun T => if e ∈ T then p T else 0)
    (fun T _ => by split; exact hp.1 T; exact le_rfl) (mem_univ S)
  rw [if_pos he] at hh
  rw [le_antisymm (hh.trans (hp' e)) (hp.1 S),mul_zero]

lemma HalfSix.single_menu {n m : ℕ} {f x : Fin n → Fin m → ℝ} {g v p : Price m}
    {b W : ℝ} (hx : ∀ i e, 0 ≤ x i e) (hr : ∀ i, ∑ e, x i e ≤ 1)
    (hc : ∀ e, ∑ i, x i e ≤ 1-b) (hg : 0 ≤ g ∅) (hv : ∀ S, under g (v S) S)
    (hp : p ∈ Lottery ℝ (Bundle m)) (hl : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hb : 0 ≤ b) (bound : ceiling f g W) :
    6/7 * (revenue f x + ∑ S, v S * p S) ≤ W := by
  rcases le_total b (1/3) with small|large
  · exact pivot_pack f x g v p hx hr hc hg hv hp hl hb (by norm_num) (by linarith) bound
  exact pack f x g v p hx hr hc hg hv hp hl hb (by norm_num) (by norm_num)
    (Or.inl (by nlinarith only [large,sq_nonneg (b-1/3)])) bound
theorem half_bundle_price_low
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
    (6/7 : ℝ) *
      ((∑ i, ∑ e, x i e * f i e) + (∑ S, u S * p S) + (∑ S, v S * q S)) ≤ W := by
  have cap : ∀ a A B, Disjoint A B → valid a → avoids a (A ∪ B) →
      score f a + g A + h B ≤ W := by
    intro a A B dis ha hav
    have he (i) : worth f i (a i) = (a i).elim 0 (f i) := by cases a i <;> rfl
    simpa only [score,he] using hw a A B dis ha hav
  rcases hb.eq_or_lt with eb|hb
  · subst b
    simp only [zero_add] at hc
    rw [HalfSix.zero_menu hp hg0 hu hs hp',add_zero]
    refine HalfSix.single_menu hx hr hc hh0.ge ht hq hq' hd (f:=f) ?_
    intro a ha B haB
    simpa only [hg0,add_zero] using cap a ∅ B (by simp) ha (by simpa using haB)
  rcases hd.eq_or_lt with ed|hd
  · subst d
    simp only [add_zero] at hc
    rw [HalfSix.zero_menu hq hh0 hv ht hq',add_zero]
    refine HalfSix.single_menu hx hr hc hg0.ge hs hp hp' hb.le (f:=f) ?_
    intro a ha A haA
    simpa only [hh0,add_zero] using cap a A ∅ (by simp) ha (by simpa using haA)
  by_cases tail : b+d ≤ 2/9 ∨ 7/15 ≤ b+d
  · have h := half_bundle_price_moderate b d W f x p q g h u v hb.le hd.le hbd' hf hx hr hc
      hp hq hp' hq' hg hh hg0 hh0 hu hv hs ht hw
    rwa [if_pos tail] at h
  push Not at tail
  rcases le_total (1/3) (b+d) with high|low
  · exact half_bundle_price_middle b d W f x p q g h u v hb hd high tail.2.le hf hx hr hc
      hp hq hp' hq' hg hh hg0 hh0 hu hv hs ht hw
  let H := 7/6 - (b+d)/2
  have h1 : 1 ≤ H := by unfold H; linarith only [low]
  have h0 : 0 < H := by linarith only [h1]
  let z (i : Fin n) (j : Fin m) := x i j / H
  have rows (i) : ∑ j, z i j ≤ 1 := by
    unfold z
    rw [← sum_div,div_le_iff₀ h0]
    linarith only [hr i,h1]
  have cols (j) : ∑ i, z i j ≤ 3/4 := by
    unfold z
    rw [← sum_div,div_le_iff₀ h0]
    unfold H
    linarith only [hc j,tail.1]
  have hpay := half_bundle_price_quarters b d W f z p q g h u v hb hd low hf
    (fun i j => div_nonneg (hx i j) h0.le) rows cols hp hq hp' hq' hg0 hh0 hs ht cap
  have id : H * revenue f z = revenue f x := by
    unfold revenue
    simp only [mul_sum,z,← mul_assoc,mul_div_cancel₀ _ h0.ne']
  rw [id] at hpay
  exact hpay

theorem half_bundle_lottery_two_exceptions_low
    {n m : ℕ} (j k : Fin n) (hjk : j ≠ k) (b d : ℝ) (v p : Fin n → Finset (Fin m) → ℝ)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (up : b+d ≤ 27/50)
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
  have h := half_bundle_price_low b d W (fun i => f (σ i)) (fun i => x (σ i))
    (p j) (p k) (F j) (F k) (G j) (G k)
    hb hd up (fun i e => gain_nn (hv (σ i).val).1 _ _)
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

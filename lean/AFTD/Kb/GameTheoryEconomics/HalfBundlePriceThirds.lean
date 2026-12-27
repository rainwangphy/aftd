import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePricePad
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceFullThird
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneException
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact

/-!
# half_bundle_price_thirds

Topic: fair_division   Node: bca7d476ee6d

Provenance: helper lemma. Helper in the OP-4146 campaign on sharp conditional half-bundle lotteries, IN-2954.

For a finite nonnegative fractional matching with row bound one and column bound two thirds, take its revenue at nonnegative prices. Add expected prices of two menus with positive individual bounds summing to at most one third, the two-set cover property and zero allocation price for the empty set. This is at most seven sixths of a bound on disjoint grants with any avoiding matching.
-/

noncomputable section
namespace HalfCast
open Finset HalfMenus HalfReserve
set_option maxHeartbeats 2000000
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {n m l : ℕ}

def take (t : Fin m ↪ Fin l) (X : Bundle l) := univ.filter fun e => t e ∈ X
def push (t : Fin m ↪ Fin l) (p : Price m) (X : Bundle l) :=
  ∑ S, if S.map t = X then p S else 0

lemma back (t : Fin m ↪ Fin l) (S : Bundle m) : take t (S.map t) = S := by
  ext e
  simp [take]

lemma lift_sum (t : Fin m ↪ Fin l) (p : Price m) (v : Price l) :
    (∑ X, v X * push t p X) = ∑ S, v (S.map t) * p S := by
  unfold push
  simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp

lemma requests (t : Fin m ↪ Fin l) (p : Price m) {b : ℝ} (hb : 0 ≤ b)
    (hp : p ∈ Lottery ℝ (Bundle m)) (hl : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b) :
    push t p ∈ Lottery ℝ (Bundle l) ∧ ∀ e, (∑ S, if e ∈ S then push t p S else 0) ≤ b := by
  refine ⟨⟨fun X => sum_nonneg fun S _ => ?_,?_⟩,?_⟩
  · split
    · exact hp.1 _
    exact le_rfl
  · simpa using (lift_sum t p (fun _ => 1)).trans (by simpa using hp.2)
  intro e
  have hh := lift_sum t p (fun S => if e ∈ S then 1 else 0)
  simp only [ite_mul,one_mul,zero_mul] at hh
  rw [hh]
  by_cases h : ∃ d, t d = e
  · obtain ⟨d,rfl⟩ := h
    simpa using hl d
  have hz (S : Bundle m) : e ∉ S.map t := by
    intro he
    obtain ⟨d,_,hd⟩ := mem_map.mp he
    exact h ⟨d,hd⟩
  simpa [hz] using hb

lemma covers (t : Fin m ↪ Fin l) (g u : Price m) (hs : ∀ S, under g (u S) S) :
    ∀ X, under (g ∘ take t) ((u ∘ take t) X) X := by
  intro X A B h
  apply hs (take t X) (take t A) (take t B)
  intro e he
  simpa [take] using h (mem_filter.mp he).2

lemma transfer (σ : (I ⊕ J) ≃ Fin n) (τ : (Fin m ⊕ K) ≃ Fin l)
    (f : I → Fin m → ℝ) (F : I ⊕ J → Fin m ⊕ K → ℝ)
    (he : ∀ i e, F (.inl i) (.inl e) = f i e)
    (hr : ∀ i e, F (.inr i) e = 0) (hc : ∀ i e, F i (.inr e) = 0)
    (a : Fin n → Option (Fin l)) (ha : valid a)
    (t : Fin m ↪ Fin l) (ht : ∀ e, t e = τ (.inl e)) :
    ∃ z : I → Option (Fin m), valid z ∧
      score f z = score (fun i e => F (σ.symm i) (τ.symm e)) a ∧
      ∀ i e, z i = some e → a (σ (.inl i)) = some (t e) := by
  let z (i : I) := (a (σ (.inl i))).bind fun e => (τ.symm e).getLeft?
  have loc (i e) (hz : z i = some e) : a (σ (.inl i)) = some (t e) := by
    unfold z at hz
    cases hu : a (σ (.inl i)) with
    | none => simp [hu] at hz
    | some d =>
      cases hv : τ.symm d with
      | inl k =>
        have hk : k = e := by simpa [hu,hv] using hz
        subst k
        rw [ht,← hv,Equiv.apply_symm_apply]
      | inr k => simp [hu,hv] at hz
  refine ⟨z,fun i j e hi hj =>
    Sum.inl.inj (σ.injective (ha _ _ _ (loc i e hi) (loc j e hj))),?_,loc⟩
  let H (i : Fin n) := worth (fun i e => F (σ.symm i) (τ.symm e)) i (a i)
  have h0 (j : J) : H (σ (.inr j)) = 0 := by
    unfold H
    cases a (σ (.inr j)) <;> simp [worth,hr]
  change (∑ i, worth f i (z i)) = ∑ i, H i
  rw [← Equiv.sum_comp σ,Fintype.sum_sum_type]
  simp only [h0,sum_const_zero,add_zero]
  refine sum_congr rfl fun i _ => ?_
  unfold H z
  cases hu : a (σ (.inl i)) with
  | none => rfl
  | some e => cases hv : τ.symm e <;> simp [worth,hv,he,hc]
end HalfCast
end

open Finset HalfMenus HalfReserve
set_option maxHeartbeats 2500000

theorem half_bundle_price_thirds
    {I : Type} [Fintype I] {m : ℕ}
    (b d W : ℝ) (f x : I → Fin m → ℝ) (p q g h u v : Price m)
    (hb : 0 < b) (hd : 0 < d) (hbd : b+d ≤ 1/3)
    (hf : ∀ i e, 0 ≤ f i e) (hx : ∀ i e, 0 ≤ x i e)
    (hr : ∀ i, (∑ e, x i e) ≤ 1) (hc : ∀ e, (∑ i, x i e) ≤ 2/3)
    (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d)
    (hg0 : g ∅ = 0) (hh0 : h ∅ = 0)
    (hs : ∀ S, under g (u S) S) (ht : ∀ T, under h (v T) T)
    (hw : ∀ a A B, Disjoint A B → valid a → avoids a (A ∪ B) →
      score f a + g A + h B ≤ W) :
    6/7 * (revenue f x + (∑ S, u S * p S) + (∑ T, v T * q T)) ≤ W := by
  classical
  let J := I ⊕ (Fin m × Fin 2)
  let K := (Fin m × Fin 2) ⊕ (I × Fin 3)
  let n := Fintype.card (I ⊕ J)
  let l := Fintype.card (Fin m ⊕ K)
  let σ : (I ⊕ J) ≃ Fin n := Fintype.equivFin _
  let τ : (Fin m ⊕ K) ≃ Fin l := Fintype.equivFin _
  let t : Fin m ↪ Fin l := ⟨fun e => τ (.inl e),fun _ _ he => Sum.inl.inj (τ.injective he)⟩
  obtain ⟨F,X,hF,hX,hR,hC,rev,he,hF1,hF2⟩ := half_bundle_price_pad f x hf hx hr hc
  let F' i e := F (σ.symm i) (τ.symm e)
  let X' i e := X (σ.symm i) (τ.symm e)
  have hR' (i) : ∑ e, X' i e = 3 := (Equiv.sum_comp τ.symm _).trans (hR _)
  have hC' (e) : ∑ i, X' i e = 2 :=
    (Equiv.sum_comp σ.symm (fun j => X j (τ.symm e))).trans (hC _)
  have rev' : revenue F' X' = 3 * revenue f x := by
    unfold revenue
    rw [rev]
    exact Fintype.sum_equiv σ.symm _ _ (fun i => Fintype.sum_equiv τ.symm _ _ (fun e => rfl))
  obtain ⟨hP,hP'⟩ := HalfCast.requests t p hb.le hp hp'
  obtain ⟨hQ,hQ'⟩ := HalfCast.requests t q hd.le hq hq'
  let pull := HalfCast.take t
  have he' : pull ∅ = ∅ := by simp [pull,HalfCast.take]
  have hw' (a : Fin n → Option (Fin l)) (A B : Bundle l) (hab : Disjoint A B) (ha : valid a)
      (hav : avoids a (A ∪ B)) : score F' a + (g ∘ pull) A + (h ∘ pull) B ≤ W := by
    obtain ⟨z,hz,hrev,hz'⟩ := HalfCast.transfer σ τ f F he hF1 hF2 a ha t (fun _ => rfl)
    have hd : Disjoint (pull A) (pull B) := disjoint_left.mpr fun e he he' =>
      disjoint_left.mp hab (mem_filter.mp he).2 (mem_filter.mp he').2
    have havo : avoids z (pull A ∪ pull B) := by
      intro i e he hz
      apply hav _ _ _ (hz' i e hz)
      simpa [pull,HalfCast.take] using he
    change score (fun i e => F (σ.symm i) (τ.symm e)) a + g (pull A) + h (pull B) ≤ W
    rw [← hrev]
    exact hw _ _ _ hd hz havo
  have hall := half_bundle_price_full_third b d W F' X' (HalfCast.push t p) (HalfCast.push t q)
    (g ∘ pull) (h ∘ pull) (u ∘ pull) (v ∘ pull) hb hd hbd (fun _ _ => hF _ _)
    (fun _ _ => hX _ _) hR' hC' hP hQ hP' hQ' (by simp [he',hg0]) (by simp [he',hh0])
    (HalfCast.covers t g u hs) (HalfCast.covers t h v ht) hw'
  rw [rev', HalfCast.lift_sum t p (u ∘ pull),HalfCast.lift_sum t q (v ∘ pull)] at hall
  simp only [Function.comp_apply,pull,HalfCast.back] at hall
  linarith only [hall]

import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneExceptionSharp
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneException
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact

/-!
# half_bundle_price_fixed_reserve

Topic: fair_division   Node: 360c63d7a557

Provenance: helper lemma. Helper for OP-4146, two exceptional menus with a background matching, IN-2954.

Two menus have good loads at most b and d respectively, with b,d nonnegative and b+d at most one. Their request prices are attained on at least one side of every cover by two sets. The first allocation price vanishes on the empty set. If W bounds all disjoint allocation prices with an avoiding partial matching, the sum of expected menu prices and 1−b−d times the best background matching price is at most W.
-/

noncomputable section
namespace HalfCover
open Finset HalfMenus HalfReserve
open scoped Classical
variable {m : ℕ} {p q u v g h : Price m} {b d E : ℝ}
set_option maxHeartbeats 1100000

def net (u g : Price m) (S : Bundle m) :=
  (S.powerset).sup' ⟨∅,mem_powerset.mpr (empty_subset _)⟩ (fun A => g A - u A)

lemma net_under (fee : Price m) (mono : Monotone fee)
    (hs : ∀ S, under g (u S) S) (S : Bundle m) :
    under (net fee g) (u S - fee S) S := by
  intro A B he
  have hsub : S ⊆ (S ∩ A) ∪ (S ∩ B) := by
    intro x hx
    rcases mem_union.mp (he hx) with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hx,h⟩)
  have side (T : Bundle m) (z : u S ≤ g (S ∩ T)) : u S - fee S ≤ net fee g T := by
    refine le_trans (sub_le_sub z (mono (show S ∩ T ⊆ S from inter_subset_left))) ?_
    exact le_sup' (fun A => g A - fee A) (mem_powerset.mpr (show S ∩ T ⊆ T from inter_subset_right))
  exact (hs S _ _ hsub).imp (side A) (side B)

lemma net_get (fee g : Price m) (S : Bundle m) :
    ∃ A ⊆ S, net fee g S = g A - fee A := by
  obtain ⟨A,hA,hA'⟩ := exists_mem_eq_sup'
    (show (S.powerset).Nonempty from ⟨∅,mem_powerset.mpr (empty_subset _)⟩) (fun A => g A - fee A)
  exact ⟨A,mem_powerset.mp hA,hA'⟩

lemma adjusted (fee : Price m) (mono : Monotone fee) (z : fee ∅ = 0)
    (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d) (hbd : b+d ≤ 1)
    (hs : ∀ S, under g (u S) S) (ht : ∀ S, under h (v S) S) (hg0 : g ∅ = 0)
    (bound : ∀ A B, Disjoint A B → g A + h B ≤ E + fee A + fee B) :
    (∑ S, u S * p S) + (∑ S, v S * q S) ≤ E +
      (∑ S, fee S * p S) + (∑ S, fee S * q S) := by
  have zero : net fee g ∅ = 0 := by
    obtain ⟨A,hA,hA'⟩ := net_get fee g ∅
    rw [hA',subset_empty.mp hA,hg0,z,sub_zero]
  obtain ⟨X,Y,hd,hcost⟩ := two_price p q (fun S => u S - fee S) (fun S => v S - fee S)
    hp hq (net_under fee mono hs) (net_under fee mono ht) zero
    (fun e => (add_le_add (hp' e) (hq' e)).trans hbd)
  obtain ⟨A,hA,hA'⟩ := net_get fee g X
  obtain ⟨B,hB,hB'⟩ := net_get fee h Y
  rw [hA',hB'] at hcost
  simp only [sub_mul,sum_sub_distrib] at hcost
  linarith only [hcost,bound A B (hd.mono hA hB)]
end HalfCover
end
open Finset HalfMenus HalfReserve

theorem half_bundle_price_fixed_reserve
    {n m : ℕ} (b d W : ℝ) (f : Fin n → Fin m → ℝ)
    (p q g h u v : Finset (Fin m) → ℝ)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : b + d ≤ 1)
    (hp : p ∈ Lottery ℝ (Finset (Fin m))) (hq : q ∈ Lottery ℝ (Finset (Fin m)))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d)
    (hg0 : g ∅ = 0)
    (hs : ∀ S A B, S ⊆ A ∪ B → u S ≤ g A ∨ u S ≤ g B)
    (ht : ∀ S A B, S ⊆ A ∪ B → v S ≤ h A ∨ v S ≤ h B)
    (hw : ∀ (a : Fin n → Option (Fin m)) (A B : Finset (Fin m)), Disjoint A B →
      (∀ i j e, a i = some e → a j = some e → i = j) →
      (∀ i e, e ∈ A ∪ B → a i ≠ some e) →
      (∑ i, (a i).elim 0 (f i)) + g A + h B ≤ W) :
    (1 - (b+d)) * HalfReserve.best f ∅ + (∑ S, u S * p S) + (∑ S, v S * q S) ≤ W := by
  classical
  obtain ⟨o,ho,_,he⟩ := pick f ∅
  have opt (a) (ha : valid a) : score f a ≤ score f o := he ▸ top f ha
  have hb0 : valid (blank (I:=Fin n) (m:=m)) := by simp [valid,blank]
  let pay := cost f o blank
  have nn (S) : 0 ≤ pay S := sub_nonneg.mpr (opt _ (switch_valid ho hb0 S))
  have zero : pay ∅ = 0 := by simp [pay,cost_sum f o hb0 ∅]
  have mono : Monotone pay := by
    intro S T hst
    unfold pay
    rw [cost_sum f o hb0 S,cost_sum f o hb0 T]
    exact sum_le_sum_of_subset_of_nonneg hst fun _ _ _ => nn _
  have bound (A B) (dis : Disjoint A B) : g A + h B ≤ W - score f o + pay A + pay B := by
    let t := switch o blank (A ∪ B)
    have ht' : valid t := switch_valid ho hb0 _
    have av : avoids t (A ∪ B) := by
      intro i e he'
      exact switch_avoid o blank _ e he' (by simp [blank]) i
    have hfun (i) : worth f i (t i) = (t i).elim 0 (f i) := by cases t i <;> rfl
    have a : score f t + g A + h B ≤ W := by
      simpa only [score,hfun] using hw t A B dis ht' av
    have fee : pay (A ∪ B) = pay A + pay B := by
      unfold pay
      rw [cost_sum f o hb0 (A ∪ B),sum_union dis,cost_sum f o hb0 A,cost_sum f o hb0 B]
    change score f o - score f t = _ at fee
    linarith only [a,fee]
  have t := HalfCover.adjusted pay mono zero hp hq hp' hq' hbd
    (g:=g) (h:=h) (u:=u) (v:=v) hs ht hg0 bound
  have a := avg_cost f ho hb0 opt p hp' hb
  have k := avg_cost f ho hb0 opt q hq' hd
  have z : score f (blank (I:=Fin n) (m:=m)) = 0 := by simp [score,blank,worth]
  rw [z] at a k
  rw [he]
  unfold pay at t
  linarith only [t,a,k]

import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneExceptionSharp
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneException
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact

/-!
# half_bundle_joint_split_loss_obstruction

Topic: fair_division   Node: 2e9a03e8f57c

Provenance: helper lemma. OP-4146, IN-3199. The two disjoint majority triples in the return note of IN-2861, applied to the direct joint extension of HalfReserve.split_loss in half_bundle_lottery_one_exception_sharp.

Take five background agents who can each take any one of six goods at unit price. For a set U let R(U) be the maximum matching price after removing U and let D(U)=R(∅)−R(U). There are disjoint triples S and T each with a price function paying two exactly when at least two of the triple are granted, and zero otherwise. In every two-set cover of either triple at least one side earns two for that triple. The sum of the prices of disjoint grants A and B for the respective triples, plus R(A∪B), is at most six. Nevertheless 2(6−R(∅)) + D(S∪T) + the sum of D({e}) over S∪T is strictly less than twice the total request price of four.
-/

open Finset HalfMenus HalfReserve
set_option maxHeartbeats 1600000
namespace HalfTripleGap
noncomputable section

def fee (S A : Bundle 6) : ℝ := if 2 ≤ (A ∩ S).card then 2 else 0
def units (_ : Fin 5) (_ : Fin 6) : ℝ := 1

lemma fee_le (S A : Bundle 6) : fee S A ≤ A.card := by
  unfold fee
  split
  · rename_i h
    exact_mod_cast h.trans (card_le_card (inter_subset_left (s₁:=A) (s₂:=S)))
  · positivity

lemma cover (S : Bundle 6) (hS : S.card = 3) : under (fee S) 2 S := by
  intro A B h
  have hs : S ⊆ (A ∩ S) ∪ (B ∩ S) := by
    intro i hi
    rcases mem_union.mp (h hi) with a|b
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨a,hi⟩))
    exact mem_union.mpr (.inr (mem_inter.mpr ⟨b,hi⟩))
  have ht := (card_le_card hs).trans (card_union_le _ _)
  rcases (show 2 ≤ (A ∩ S).card ∨ 2 ≤ (B ∩ S).card by omega) with hA|hB
  · exact Or.inl (by simp [fee,hA])
  · exact Or.inr (by simp [fee,hB])

lemma capacity (U : Bundle 6) : best units U + U.card ≤ 6 := by
  obtain ⟨a,ha,hU,he⟩ := pick units U
  have hw (i : Fin 5) : worth units i (a i) = ∑ e, ticket a i e := by
    cases h : a i <;> simp [h,ticket,worth,units]
  have hc (e : Fin 6) : (∑ i, ticket a i e) + (if e ∈ U then (1 : ℝ) else 0) ≤ 1 := by
    by_cases h : e ∈ U
    · simp [ticket,h,fun i => hU i e h]
    simpa [h] using ticket_col ha e
  have hs := sum_le_sum (s := univ) fun e _ => hc e
  have hcard : (∑ e, if e ∈ U then (1 : ℝ) else 0) = U.card := by
    rw [← sum_filter]
    simp
  rw [sum_add_distrib,hcard,sum_comm (f := fun e i => ticket a i e)] at hs
  rw [he,score]
  simp_rw [hw]
  simpa using hs

lemma full : best units ∅ ≤ 5 := by
  obtain ⟨a,_,_,he⟩ := pick units ∅
  have h (i : Fin 5) : worth units i (a i) ≤ 1 := by
    cases a i <;> simp [worth,units]
  rw [he,score]
  simpa using (sum_le_sum (s := univ) fun i _ => h i)

lemma save (e : Fin 6) : 5 ≤ best units {e} := by
  let a (i : Fin 5) := some (e.succAbove i)
  have ha : valid a := by
    intro i j d hi hj
    exact Fin.succAbove_right_injective (p := e) (Option.some.inj (hi.trans hj.symm))
  have hh : avoids a {e} := by
    intro i d hd
    obtain rfl := mem_singleton.mp hd
    simp [a,Fin.succAbove_ne]
  simpa [score,worth,a,units] using test units ha hh

end
end HalfTripleGap

open HalfTripleGap

theorem half_bundle_joint_split_loss_obstruction :
    ∃ S T : Bundle 6, S.card = 3 ∧ T.card = 3 ∧ Disjoint S T ∧
      under (fee S) 2 S ∧ under (fee T) 2 T ∧
      (∀ A B : Bundle 6, Disjoint A B → best units (A ∪ B) + fee S A + fee T B ≤ 6) ∧
      2*(6 - best units ∅) + damage units (S ∪ T) +
        (∑ e ∈ S ∪ T, damage units {e}) < 2*(2+2) := by
  let S : Bundle 6 := {0,1,2}
  let T : Bundle 6 := {3,4,5}
  have hS : S.card = 3 := by decide
  have hT : T.card = 3 := by decide
  refine ⟨S,T,hS,hT,by decide,HalfTripleGap.cover S hS,HalfTripleGap.cover T hT,?_,?_⟩
  · intro A B h
    have hcap := capacity (A ∪ B)
    rw [card_union_of_disjoint h,Nat.cast_add] at hcap
    linarith only [hcap,fee_le S A,fee_le T B]
  have hbase := (damage_nn units {0})
  unfold damage at hbase
  have hem : 0 ≤ best units (S ∪ T) := by
    have h := blank_ok (I := Fin 5) (S ∪ T)
    simpa [score,blank,worth] using test units h.1 h.2
  have hsing : (∑ e ∈ S ∪ T, damage units {e}) ≤ 0 := by
    refine sum_nonpos fun e _ => ?_
    exact sub_nonpos.mpr (HalfTripleGap.full.trans (save e))
  unfold damage at hsing ⊢
  linarith only [hbase,save 0,hem,hsing]

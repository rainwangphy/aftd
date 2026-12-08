import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanSharpBlockLanguageScore
import AFTD.Kb.Tcs.RecamanWitnessOfCumulativeAreas
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.RecamanWordDisplacementArea
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.RecamanSharpSignBlock
import AFTD.Kb.Tcs.FiniteWalkWitness

/-!
# recaman_arbitrary_sharp_block_concatenation

Topic: combinatorics   Node: b99aabbcb95e

Provenance: original. Related work: OP-2872, https://arxiv.org/html/2612.03291v1 §7; finite sign walks and exact witness windows.

For any finite concatenation of −+++ and −−++++−+++, the induced walk has exactly as many witnessed up-steps as it has down-steps.
-/

namespace RecamanSharp


def path (w : List Bool) (i : Fin (w.length+1)) : ℤ := (RecamanProgram.sig (w.take i.val)).1
def areaAt (w : List Bool) (i : Fin (w.length+1)) : ℤ := (RecamanProgram.sig (w.take i.val)).2

theorem at_split (w : List Bool) (i : Fin w.length) (s : Fin (w.length+1))
    (l r : List Bool) (hl : s.val=l.length) (hr : l++r=w.take i.val) :
    finite_walk_witness (path w) s i ↔ RecamanProgram.sig r=(1,-1) := by
  have hlen : l.length+r.length=i.val := by
    have h := congrArg List.length hr
    simpa [List.length_take,Nat.min_eq_left i.isLt.le] using h
  have hsrc : w.take s.val=l := by
    have key : (w.take i.val).take l.length=l := by rw [←hr,List.take_left]
    rw [List.take_take,Nat.min_eq_left (by omega)] at key
    simpa [hl] using key
  have step (j : Fin w.length) : areaAt w j.succ=areaAt w j.castSucc+path w j.castSucc :=
    congrArg Prod.snd (RecamanProgram.step_values w j)
  rw [recaman_witness_of_cumulative_areas _ _ step]
  have e := RecamanProgram.append l r
  rw [hr] at e
  have height := congrArg Prod.fst e
  have area := congrArg Prod.snd e
  change path w i.castSucc = (RecamanProgram.sig l).1+(RecamanProgram.sig r).1 at height
  change areaAt w i.castSucc = (RecamanProgram.sig l).2+(RecamanProgram.sig r).2+(r.length:ℤ)*(RecamanProgram.sig l).1 at area
  have len : (i.val:ℤ)-(s.val:ℤ)=(r.length:ℤ) := by omega
  have us : path w s=(RecamanProgram.sig l).1 := by simp only [path,hsrc]
  have asrc : areaAt w s=(RecamanProgram.sig l).2 := by simp only [areaAt,hsrc]
  rw [height,area,len,us,asrc]
  constructor
  · rintro ⟨_,h,a⟩
    apply Prod.ext <;> simp only <;> linarith
  · intro v
    have rp : 0< r.length := by
      by_contra! hz
      have empty : r=[] := List.length_eq_zero_iff.mp (by omega)
      rw [empty] at v
      norm_num [RecamanProgram.sig,recaman_word_displacement_area] at v
    refine ⟨show s.val< i.val by omega,?_,?_⟩ <;> rw [v] <;> simp only <;> ring

theorem witness_query (w : List Bool) (i : Fin w.length) :
    (∃ z : Fin (w.length+1), finite_walk_witness (path w) z i) ↔ query (w.take i.val)=true := by
  rw [query_true]
  constructor
  · rintro ⟨s,hs⟩
    let x := w.take i.val
    have lx : x.length=i.val := by simp [x,List.length_take,Nat.min_eq_left i.isLt.le]
    have le : s.val≤ i.val := hs.1.le
    let l := x.take s.val
    let r := x.drop s.val
    have eq : l++r=x := List.take_append_drop _ _
    have hl : s.val=l.length := by simp [l,List.length_take,lx,Nat.min_eq_left le]
    exact ⟨r,⟨l,eq⟩,(at_split w i s l r hl eq).mp hs⟩
  · rintro ⟨r,⟨l,eq⟩,v⟩
    have hl := congrArg List.length eq
    simp only [List.length_append,List.length_take,Nat.min_eq_left i.isLt.le] at hl
    let s : Fin (w.length+1) := ⟨l.length,by omega⟩
    exact ⟨s,(at_split w i s l r rfl eq).mpr v⟩

theorem step_direction (w : List Bool) (i : Fin w.length) :
    (path w i.succ=path w i.castSucc+1 ↔ w[i.val]?.getD false=true) ∧
    (path w i.succ=path w i.castSucc-1 ↔ w[i.val]?.getD false=false) := by
  have h := congrArg Prod.fst (RecamanProgram.step_values w i)
  change path w i.succ=path w i.castSucc+(if w[i.val] then (1:ℤ) else -1) at h
  rw [List.getElem?_eq_getElem i.isLt]
  cases hb : w[i.val] <;> simp [hb] at h ⊢ <;> omega

theorem score_card (w : List Bool) : (finite_walk_witnessed_up_steps (path w)).card=score [] w := by
  classical
  unfold finite_walk_witnessed_up_steps score
  rw [Finset.card_filter,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp only [(step_direction w i).1,witness_query,List.nil_append,Bool.and_eq_true]

theorem count_false_sum (w : List Bool) :
    (∑ k ∈ Finset.range w.length, if w[k]?.getD false then (0:ℕ) else 1)=w.count false := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [List.length_cons,Finset.sum_range_succ']
    cases b <;> simp [List.count_cons,ih,Nat.add_comm]

theorem down_card (w : List Bool) : (finite_walk_down_steps (path w)).card=w.count false := by
  classical
  unfold finite_walk_down_steps
  rw [Finset.card_filter,←count_false_sum,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp only [(step_direction w i).2]
  cases h : w[i.val]?.getD false <;> simp [h]

end RecamanSharp

theorem recaman_arbitrary_sharp_block_concatenation (blocks : List Bool) :
    let w := blocks.flatMap recaman_sharp_sign_block
    let u : Fin (w.length+1) → ℤ := fun i => (recaman_word_displacement_area (w.take i.val)).1
    (finite_walk_witnessed_up_steps u).card=(finite_walk_down_steps u).card := by
  change (finite_walk_witnessed_up_steps (RecamanSharp.path _)).card =
    (finite_walk_down_steps (RecamanSharp.path _)).card
  rw [RecamanSharp.score_card,RecamanSharp.down_card]
  exact recaman_sharp_block_language_score blocks

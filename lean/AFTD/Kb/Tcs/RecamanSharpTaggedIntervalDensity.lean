import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanShallowTaggedFactorExclusions
import AFTD.Kb.Tcs.RecamanDeepTwoVacancyWordCertificate
import AFTD.Kb.Tcs.RecamanLocalShallowChargeDensity
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.RecamanShallowChargeFactorExclusions
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.NatSegment

/-!
# recaman_sharp_tagged_interval_density

Topic: combinatorics   Node: e23ff34db44e

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§5, 7 and 9. The finite sign-walk and area witness are from the paper. These structural statements concern the internal matching route.

An interval of length n and displacement H with K descents left unassigned by the canonical shallow matching satisfies 2n minus 5H at most 23 plus 10K.
-/

set_option maxRecDepth 16384

namespace ShallowTag

theorem verified_table : (List.range rows.size).all (fun i => checkRow (lookup i)) = true := by
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 65536 in decide +kernel

end ShallowTag

namespace ShallowTag
set_option maxRecDepth 8192

theorem row_sound (i : ℕ) (hi : i< rows.size) : (lookup i).value≤ 23 ∧
    ∀ c ∈ alphabet, checkEdge (lookup i) c=true := by
  have e := List.all_eq_true.mp verified_table i (List.mem_range.mpr hi)
  simpa only [checkRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using e

theorem trace_suffix (w : List Char) (letters : ∀ c∈w,c∈alphabet) (h : safe w) :
    ∃ i : Fin rows.size, (lookup i.val).word.toList <:+ w ∧ weight w≤ (lookup i.val).value := by
  have trace (p : List Char) (sub : p <+: w) : ∃ i : Fin rows.size,
      (lookup i.val).word.toList <:+ p ∧ weight p≤ (lookup i.val).value := by
    induction p using List.reverseRecOn with
    | nil => exact ⟨⟨0,by decide⟩,by decide,by decide⟩
    | append_singleton p c ih =>
      have pw : p <+: w := (List.prefix_append p [c]).trans sub
      obtain ⟨i,old,acc⟩ := ih pw
      let a := lookup i.val
      have inAlpha : c∈alphabet := letters c (sub.sublist.subset (by simp))
      have checked := (row_sound _ i.isLt).2 c inAlpha
      let j := transition a c
      have sq : a.word.toList++[c] <:+ p++[c] := by
        obtain ⟨x,eq⟩ := old
        exact ⟨x,by simpa only [a,←List.append_assoc,eq]⟩
      by_cases ok : j< rows.size
      · change checkEdge a c=true at checked
        have val : (lookup j).word.toList <:+ a.word.toList++[c] ∧ a.value+gain c≤ (lookup j).value := by
          simpa [checkEdge,j,ok] using checked
        refine ⟨⟨j,ok⟩,val.1.trans sq,?_⟩
        have e : weight (p++[c])=weight p+gain c := by simp [weight]
        change weight p≤ a.value at acc
        change weight (p++[c]) ≤ (lookup j).value
        rw [e]
        have edge := val.2
        omega
      · change checkEdge a c=true at checked
        have val : j-rows.size< rules.size ∧ ending (atRule (j-rows.size)).word.toList (a.word.toList++[c])=true := by
          simpa [checkEdge,show ¬transition a c< rows.size from ok,j] using checked
        obtain ⟨y,tail,hmatch⟩ := List.any_eq_true.mp val.2
        have ys := (List.mem_tails _ _).mp tail
        have inf := (ys.trans sq).isInfix.trans sub.isInfix
        have impossible := h ⟨_,val.1⟩ y inf
        rw [hmatch] at impossible
        contradiction
  exact trace w (List.prefix_refl _)

theorem bounded_weight (w : List Char) (letters : ∀ c∈w,c∈alphabet) (h : safe w) : weight w≤ 23 := by
  obtain ⟨i,_,bound⟩ := trace_suffix w letters h
  exact bound.trans (row_sound _ i.isLt).1

end ShallowTag

namespace ShallowTag
open ShallowFrontier
open scoped Classical

theorem local_paid_weight {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (a n : ℕ) (bd : a+n≤ N) :
    weight (tags u a n)≤ 23 :=
  bounded_weight _ (tags_alpha u a n) (safe_tags u hu a n bd)

end ShallowTag

namespace ShallowTag
open ShallowFrontier
open scoped Classical

theorem letter_cost {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (d : Fin N) :
    gain (tag u d.val) = (if signAt u d.val then (-3:ℤ) else 7) -
      (if free u d then 10 else 0) := by
  classical
  have down : d∈finite_walk_down_steps u ↔ signAt u d.val=false := by
    constructor
    · intro e
      have val := (Finset.mem_filter.mp e).2
      simp [signAt,H,point_succ,point_cast,val] <;> omega
    · exact down_from_letter u hu d
  have key : (∃ e : Fin N, e.val=d.val ∧ paid u e) ↔ paid u d := by
    constructor
    · rintro ⟨e,ev,he⟩
      simpa only [Fin.ext ev] using he
    · exact fun h => ⟨d,rfl,h⟩
  have fr : free u d ↔ signAt u d.val=false ∧ ¬paid u d := and_congr_left (fun _ => down)
  cases s : signAt u d.val <;> by_cases p : paid u d <;> simp [tag,s,gain,key,p,fr]

theorem weight_balance {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (a n : ℕ) (bd : a+n≤ N) : weight (tags u a n)=cost (ShallowFrontier.segment u a n)-10*(vacancies u a n:ℤ) := by
  classical
  induction n with
  | zero => simp [tags,weight,ShallowFrontier.segment,cost,vacancies]
  | succ n ih =>
    let d : Fin N := ⟨a+n,by omega⟩
    have same : freeAt u (a+n) ↔ free u d := by
      constructor
      · rintro ⟨e,ev,fr⟩
        simpa only [show e=d from Fin.ext ev] using fr
      · exact fun h => ⟨d,rfl,h⟩
    have step := letter_cost u hu d
    change gain (tag u (a+n)) = _ at step
    have singleW : weight (tags u (a+n) 1)=gain (tag u (a+n)) := by simp [weight,tags]
    have singleC : cost (ShallowFrontier.segment u (a+n) 1) = if signAt u (a+n) then (-3:ℤ) else 7 := by simp [cost,ShallowFrontier.segment]
    have singleV : vacancies u (a+n) 1 = if free u d then 1 else 0 := by simp only [vacancies,Finset.sum_range_one,Nat.add_zero,same]
    rw [tags_add,weight_append,singleW,seg_add,cost_append,singleC,vacancies_add,singleV,ih (by omega)]
    change gain (tag u (a+n))=(if signAt u (a+n) then (-3:ℤ) else 7)-(if free u d then 10 else 0) at step
    by_cases f : free u d <;> simp [f] at step ⊢ <;> omega

end ShallowTag

theorem recaman_sharp_tagged_interval_density {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (a n : ℕ) (bd : a+n ≤ N) :
    2*(n:ℤ)-5*(ShallowFrontier.H u (a+n)-ShallowFrontier.H u a) ≤
      23+10*(ShallowFrontier.vacancies u a n:ℤ) := by
  have obs := congrArg Prod.fst (ShallowFrontier.observe u hu a n bd)
  have id := ShallowFrontier.cost_mass (ShallowFrontier.segment u a n).reverse
  simp only [List.reverse_reverse,List.length_reverse,ShallowFrontier.seg_len,obs] at id
  have h := ShallowTag.local_paid_weight u hu a n bd
  rw [ShallowTag.weight_balance u hu a n bd,id] at h
  omega

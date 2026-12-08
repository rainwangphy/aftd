import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanAfterPeelingPairProperty
import AFTD.Kb.Tcs.RecamanRigidPeeling
import AFTD.Kb.Tcs.RecamanSharpTaggedIntervalDensity
import AFTD.Kb.Tcs.RecamanSharpTaggedWitnessLag
import AFTD.Kb.Tcs.RecamanDeepTwoVacancyWordCertificate
import AFTD.Kb.Tcs.FinitePrefixCodeReservesLastDescent
import AFTD.Kb.Tcs.RecamanShallowTaggedFactorExclusions
import AFTD.Kb.Tcs.RecamanShallowChargeFactorExclusions
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.RecamanDeepWindowTwoUnreservedDescents
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.RecamanWitnessLengthModFour
import AFTD.Kb.Tcs.RecamanTwoVacancyPayers
import AFTD.Kb.Tcs.RecamanLocalShallowChargeDensity
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.Tcs.RecamanFloorAreaCharge
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.RecamanLevelArea
import AFTD.Kb.Tcs.RecamanRigidPeelingProperty
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanDeepFreeWindowDescents
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.CslibURMStateExt
import AFTD.Kb.GameTheoryEconomics.Strict
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.NatSegment

/-!
# recaman_after_peeling_pair_expansion

Topic: combinatorics   Node: a21209e7b36c

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§5 and 7. The first simultaneous deletion and its residual windows are internal reductions.

Any two remaining deep windows collectively retain three distinct free descents after the first round of assignments.
-/

set_option maxRecDepth 16384

namespace RecamanResidualCode
open RecamanPairSearch

def payCodes : List (List Char) := [
  "AUPP++++".toList,
  "AUP++++++PP+".toList,
  "A+UPP++++P+++PP+".toList]
def targetCodes : List (List Char) := [
  "U++++UPP+++A+".toList,
  "U+++AUPP++++".toList,
  "U+++PP+++UPP+++A+".toList,
  "U++AUPP++++P+++PP+".toList,
  "U+A+UPP++++".toList,
  "U+AUPP++++".toList,
  "U+P+++++AUP++".toList,
  "U+P++++UPP+++A+".toList,
  "U+P+++PP+++UPP+++A+".toList,
  "U+PP++++P+++P+UA+".toList,
  "UAUP++++".toList,
  "UPP++++P+++++AUPP++".toList,
  "UPP++++P++++PU++PP+".toList,
  "UPP++++P+++PU++PP+++PP+".toList,
  "UPP++++P+U+P+++PP+".toList,
  "UPP++++U+A+".toList,
  "UPP+++PP+++U+A+".toList,
  "UPP+++PP+U+++A+".toList,
  "UPP+++PU+P+++A+".toList,
  "UPU++P+++A+".toList]

theorem target_prefix_free : ∀ x∈targetCodes, ∀ y∈targetCodes, x <+: y → x=y := by
  have checked : targetCodes.all (fun x => targetCodes.all (fun y => decide (x <+: y → x=y)))=true := by
    set_option maxRecDepth 16384 in decide +kernel
  exact fun x hx y hy => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked x hx) y hy)

def project (x : Char) := if x='A' then 'U' else x

def safeTail : List Char → List Char → Bool
  | _,[] => true
  | rawRev,c::cs => permitted (project c::rawRev) && safeTail (project c::rawRev) cs

def fitsTerminal (rawRev pending : List Char) : Bool :=
  match pending with
  | [] => true
  | c::cs => c=='+' && safeTail rawRev cs

def lastOK (s : State) (rev pending : List Char) (left : ℕ) : Bool :=
  let rawRev:='+'::s.rev
  let continueOK:=fitsTerminal rawRev pending
  !terminal s || decide (s.unused < 3) || !(left==0) || !continueOK ||
    targetCodes.contains (afterFirstFree ('+'::rev).reverse)

def childLive (s : State) : Bool :=
  !(s.height==0 && s.area==0) && permitted s.rev

def possible (n : ℕ) (s : State) (left : ℕ) (precedingPayer : Bool) : Bool :=
  ShallowFrontier.remainingMoment n s.height s.area &&
    decide (2*(n:ℤ) ≤ 23+10*((2*left+(if precedingPayer then 0 else 1):ℕ):ℤ)+5*(1-s.height))

def choices : List Char → List (Char × List Char)
  | ch::cs => [(ch,cs)]
  | [] => [('+',[]),('P',[]),('U',[])]++payCodes.map (fun code => ('A',code.drop 1))

def check : ℕ → State → List Char → List Char → ℕ → Bool → Bool
  | 0,s,rev,pending,left,_ => lastOK s rev pending left
  | n+1,s,rev,pending,left,prev => !possible (n+1) s left prev || (choices pending).all (fun pair =>
    let c:=pair.1
    let q:=step s (project c)
    (c=='U' && left==0) || (c=='A' && prev) || !childLive q ||
      check n q (c::rev) pair.2 (if c=='U' then left-1 else left)
        (if c=='U' then false else if c=='A' then true else prev))

def lags : List ℕ := [3, 7, 11, 15, 19, 23, 27, 31, 35, 39 ]

inductive follows : ℕ → State → List Char → List Char → ℕ → Bool → List Char → Prop
  | finish (s : State) (rev pending : List Char) (prev : Bool)
      (ended : terminal s=true) (large : 3 ≤ s.unused) (extension : fitsTerminal ('+'::s.rev) pending=true) :
      follows 0 s rev pending 0 prev (afterFirstFree ('+'::rev).reverse)
  | next {n : ℕ} {s : State} {rev pending : List Char} {left : ℕ} {prev : Bool} {out : List Char}
      (p : Char × List Char) (fit : possible (n+1) s left prev=true) (choice : p∈choices pending)
      (fuel : (p.1=='U' && left==0)=false) (separate : (p.1=='A' && prev)=false)
      (live : childLive (step s (project p.1))=true)
      (after : follows n (step s (project p.1)) (p.1::rev) p.2
        (if p.1=='U' then left-1 else left)
        (if p.1=='U' then false else if p.1=='A' then true else prev) out) :
      follows (n+1) s rev pending left prev out

theorem accepts {n s rev pending left prev out} (path : follows n s rev pending left prev out)
    (verified : check n s rev pending left prev=true) : out∈targetCodes := by
  induction path with
  | finish s rev pending prev ended large extension =>
    simpa only [check,lastOK,ended,not_lt.mpr large,decide_false,beq_self_eq_true,
      Bool.not_true,Bool.false_or,extension,List.contains_iff_mem] using verified
  | next p fit choice fuel separate live after ih =>
    simp only [check,fit,Bool.not_true,Bool.false_or] at verified
    have h:=List.all_eq_true.mp verified p choice
    simp only [fuel,separate,live,Bool.not_true,Bool.false_or] at h
    exact ih h

end RecamanResidualCode

namespace RecamanResidualCode

noncomputable def letter {N : ℕ} (u : Fin (N+1) → ℤ) (i : ℕ) : Char := by
  classical
  exact if h : i < N then
    if (⟨i,h⟩ : Fin N)∈recaman_two_vacancy_payers u then 'A' else ShallowTag.tag u i
  else ShallowTag.tag u i

noncomputable def primitiveProperty : Prop :=
  ∀ (N : ℕ) (u : Fin (N+1) → ℤ), finite_walk N u →
    ∀ t∈finite_walk_witnessed_up_steps u \ recaman_shallow_witness_targets u,
      3 ≤ (recaman_deep_free_window_descents u t).card →
      let R:=recaman_deep_free_window_descents u t \ recaman_two_vacancy_payers u
      R.card=2 → ∀ d∈R, (∀ e∈R, d ≤ e) →
        RecamanGapCode.piece (letter u) d.val t.val∈targetCodes

theorem residual_pair (retains : recaman_rigid_peeling_property)
    (classified : primitiveProperty) : recaman_after_peeling_pair_property := by
  classical
  intro N u hu
  dsimp only
  intro a ha b hb diff largeA largeB
  let A:=recaman_deep_free_window_descents u a \ recaman_two_vacancy_payers u
  let B:=recaman_deep_free_window_descents u b \ recaman_two_vacancy_payers u
  have ea : A ∪ B = (recaman_deep_free_window_descents u a ∪ recaman_deep_free_window_descents u b) \
      recaman_two_vacancy_payers u := by ext x; simp [A,B]; tauto
  rw [←ea]
  by_contra! small
  have sa : A⊆A∪B := Finset.subset_union_left
  have sb : B⊆A∪B := Finset.subset_union_right
  have one : 2 ≤ A.card := retains N u hu a ha largeA
  have two : 2 ≤ B.card := retains N u hu b hb largeB
  have ca := Finset.card_le_card sa
  have cb := Finset.card_le_card sb
  have ea' := Finset.eq_of_subset_of_card_le sa (by omega)
  have eb' := Finset.eq_of_subset_of_card_le sb (by omega)
  have same : A=B := ea'.trans eb'.symm
  have ne : A.Nonempty := Finset.card_pos.mp (by omega)
  let d:=A.min' ne
  have da : d∈A := Finset.min'_mem _ _
  have db : d∈B := same ▸ da
  have least (x : Fin N) (hx : x∈A) : d ≤ x := Finset.min'_le _ _ hx
  have xa := classified N u hu a ha largeA (by change A.card=2; omega) d da least
  have xb := classified N u hu b hb largeB (by change B.card=2; omega) d db (fun x hx => least x (same.symm ▸ hx))
  exact diff (RecamanGapCode.decoding (letter u) {w | w∈targetCodes} target_prefix_free a b d
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp da).1).2.1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp db).1).2.1 xa xb)

end RecamanResidualCode

namespace RecamanResidualCode

theorem separated_budget {α : Type*} [LinearOrder α] (P A : Finset α) (previous : Bool)
    (separated : ∀ d∈A, ∀ e∈A, d < e → (∀ i∈A, d < i → i < e → False) → ¬(d∈P ∧ e∈P))
    (boundary : previous=true → ∀ d∈A, (∀ e∈A,d≤ e) → d∉P) :
    A.card ≤ 2*(A \ P).card+(if previous then 0 else 1) := by
  classical
  induction A using Finset.strongInductionOn generalizing previous with
  | _ A ih =>
    by_cases non : A.Nonempty
    · let d:=A.min' non
      have hd : d∈A := Finset.min'_mem A non
      have least (i : α) (hi : i∈A) : d≤ i := Finset.min'_le _ _ hi
      let B:=A.erase d
      have strict : B ⊂ A := Finset.erase_ssubset hd
      have count : B.card+1=A.card := Finset.card_erase_add_one hd
      have inc {i : α} (hi : i∈B) : i∈A := (Finset.mem_erase.mp hi).2
      have sepB : ∀ x∈B, ∀ y∈B, x<y → (∀ i∈B, x< i → i<y → False) → ¬(x∈P ∧ y∈P) := by
        intro x hx y hy xy gap
        apply separated x (inc hx) y (inc hy) xy
        intro i hi xi iy
        exact gap i (Finset.mem_erase.mpr ⟨((least x (inc hx)).trans_lt xi).ne.symm,hi⟩) xi iy
      by_cases pd : d∈P
      · have noPrev : previous=false := by
          cases previous with
          | false => rfl
          | true => exact (boundary rfl d hd least pd).elim
        have nextBoundary : true=true → ∀ e∈B, (∀ i∈B,e≤ i) → e∉P := by
          intro _ e he low pe
          have de := lt_of_le_of_ne (least e (inc he)) (Finset.mem_erase.mp he).1.symm
          apply separated d hd e (inc he) de _ ⟨pd,pe⟩
          intro i hi di ie
          exact ie.not_ge (low i (Finset.mem_erase.mpr ⟨di.ne.symm,hi⟩))
        have eq : B \ P = A \ P := by
          ext i
          simp only [B,Finset.mem_sdiff,Finset.mem_erase]
          constructor
          · exact fun h => ⟨h.1.2,h.2⟩
          · rintro ⟨ha,hp⟩
            exact ⟨⟨fun eq => hp (eq ▸ pd),ha⟩,hp⟩
        have smaller:=ih B strict true sepB nextBoundary
        rw [eq] at smaller
        change B.card ≤ 2*(A \ P).card+0 at smaller
        rw [noPrev]; change A.card ≤ 2*(A \ P).card+1; omega
      · have eq : B \ P = (A \ P).erase d := by ext i; simp [B]; tauto
        have keep : d∈A \ P := Finset.mem_sdiff.mpr ⟨hd,pd⟩
        have countKeep : (B \ P).card+1=(A \ P).card := by
          rw [eq,Finset.card_erase_add_one keep]
        have smaller:=ih B strict false sepB (by simp)
        simp only [Bool.false_eq_true,if_false] at smaller
        cases previous <;> simp <;> omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp non]

end RecamanResidualCode

set_option maxRecDepth 16384

namespace RecamanResidualCode
open RecamanPairSearch ShallowFrontier

theorem residual_lag {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (t : Fin N)
    (s : Fin (N+1)) (w : finite_walk_witness u s t)
    (latest : ∀ k,finite_walk_witness u k t → k≤ s)
    (two : ((recaman_deep_free_window_descents u t) \ recaman_two_vacancy_payers u).card=2) :
    (recaman_deep_free_window_descents u t).card ≤ 5 ∧ t.val-s.val∈lags := by
  classical
  let A:=recaman_deep_free_window_descents u t
  let P:=recaman_two_vacancy_payers u
  have bound:=separated_budget P A false (by
    intro d hd e he de gap
    obtain ⟨fe,et,_⟩:=Finset.mem_filter.mp he
    apply payers_separated u hu d e de (Finset.mem_sdiff.mp fe)
    intro i di ie freeI
    exact gap i (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr freeI,ie.trans et,
      fun s w => ((Finset.mem_filter.mp hd).2.2 s w).trans di.le⟩) di ie) (by simp)
  change A.card ≤ 2*(A \ P).card+1 at bound
  change (A \ P).card=2 at two
  rw [two] at bound
  have size : A.card ≤ 5 := bound
  have len:=recaman_sharp_tagged_witness_lag u hu s t w
  change t.val-s.val ≤ 14+5*vacancies u s.val (t.val-s.val) at len
  have qty:=latest_vacancies u t s w latest
  change vacancies u s.val (t.val-s.val)=A.card at qty
  have residue:=recaman_witness_length_mod_four N u hu s t w
  refine ⟨size,?_⟩
  simp only [lags,List.mem_cons,List.not_mem_nil,or_false]
  omega

end RecamanResidualCode

namespace RecamanResidualCode
open RecamanPairSearch ShallowFrontier ShallowTag

theorem payer_free {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (d : Fin N)
    (pd : d∈recaman_two_vacancy_payers u) : free u d := by
  obtain ⟨_,_,_,_,_,_,f,_⟩:=payer_source u hu d pd
  exact f

theorem payer_ranges_congr {α : Type*} (f g : ℕ → α) (d t : ℕ) (dt : d ≤ t)
    (same : ∀ j, d < j → j ≤ t → f j=g j) :
    RecamanGapCode.piece f d t=f d::(RecamanGapCode.piece g d t).drop 1 := by
  simp only [RecamanGapCode.piece,show t+1-d=(t-d)+1 by omega,List.range_succ_eq_map,
    List.map_cons,List.map_map,Nat.add_zero,List.drop_succ_cons,List.drop_zero,List.cons.injEq,true_and]
  apply List.map_congr_left
  intro k hk
  have bound:=List.mem_range.mp hk
  dsimp
  apply same <;> omega

theorem every_payer_starts_code {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (d : Fin N) (pd : d∈recaman_two_vacancy_payers u) :
    ∃ t : Fin N, d < t ∧ RecamanGapCode.piece (letter u) d.val t.val∈payCodes := by
  classical
  obtain ⟨t,ht,e,de,et,pair,fd,fe,gap,code,_⟩:=payer_source u hu d pd
  have hd : d∈recaman_deep_free_window_descents u t := by rw [pair]; simp
  have alone (i : Fin N) (di : d < i) (it : i ≤ t) : i∉recaman_two_vacancy_payers u := by
    intro paid
    have freeI:=payer_free u hu i paid
    by_cases endAt : i=t
    · subst i
      have down:=(Finset.mem_filter.mp freeI.1).2
      have up:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).2.1
      omega
    have inside : i∈recaman_deep_free_window_descents u t := Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr freeI,lt_of_le_of_ne it endAt,fun s w => ((Finset.mem_filter.mp hd).2.2 s w).trans di.le⟩
    rw [pair] at inside
    rcases Finset.mem_insert.mp inside with equal|eq
    · exact di.ne' equal
    · have e' : i=e := Finset.mem_singleton.mp eq
      subst i
      exact payers_separated u hu d e de fe gap ⟨pd,paid⟩
  have piece:=payer_ranges_congr (letter u) (tag u) d.val t.val
    (show d.val ≤ t.val from (de.trans et).le) (by
      intro j dj jt
      let i : Fin N:=⟨j,by have := t.isLt; omega⟩
      have no:=alone i dj jt
      have bound : j<N := by have := t.isLt; omega
      change (⟨j,bound⟩ : Fin N)∉recaman_two_vacancy_payers u at no
      simp only [letter,dif_pos bound,if_neg no])
  have head : letter u d.val='A' := by simp [letter,d.isLt,pd]
  have mapCodes : ∀ w∈rigidCodes, 'A'::w.drop 1∈payCodes := by
    have check : rigidCodes.all (fun w => payCodes.contains ('A'::w.drop 1))=true := by decide +kernel
    exact fun w h => List.contains_iff_mem.mp (List.all_eq_true.mp check w h)
  exact ⟨t,de.trans et,by rw [piece,head]; exact mapCodes _ code⟩

end RecamanResidualCode

namespace RecamanResidualCode
open RecamanPairSearch ShallowTag

noncomputable def annotation {N : ℕ} (u : Fin (N+1) → ℤ) (a n : ℕ) : List Char :=
  (List.range n).map (fun i => letter u (a+i))

theorem annotation_add {N : ℕ} (u : Fin (N+1) → ℤ) (a n m : ℕ) :
    annotation u a (n+m)=annotation u a n++annotation u (a+n) m := by
  simp [annotation,List.range_add,List.map_map,Function.comp_def,Nat.add_assoc]

theorem projected_letter {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (a : ℕ) :
    project (letter u a)=tag u a := by
  classical
  have outside : tag u a ≠ 'A' := by
    have := tags_alpha u a 1 (tag u a) (by simp [tags_one])
    simp [ShallowTag.alphabet] at this
    rcases this with h|h|h <;> simp [h]
  by_cases ha : a<N
  · let i : Fin N:=⟨a,ha⟩
    by_cases pd : i∈recaman_two_vacancy_payers u
    · have free:=(tag_free_iff u hu i).mpr (payer_free u hu i pd)
      change tag u a='U' at free
      have paidI : (⟨a,ha⟩ : Fin N)∈recaman_two_vacancy_payers u := pd
      simp [letter,ha,paidI,free,project]
    · simpa [letter,ha,project,show (⟨a,ha⟩ : Fin N)∉recaman_two_vacancy_payers u from pd,outside]
  · simp [letter,ha,project,outside]

theorem projected_annotation {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (a n : ℕ) :
    (annotation u a n).map project=tags u a n := by
  simp [annotation,tags,List.map_map,Function.comp_def,projected_letter u hu]

theorem choice_from_tape {c : Char} {tail pending : List Char}
    (alphabet : c='+' ∨ c='P' ∨ c='U' ∨ c='A')
    (pre : pending <+: c::tail)
    (payer : c='A' → ∃ xs, 'A'::xs∈payCodes ∧ xs <+: tail) :
    ∃ rest, (c,rest)∈choices pending ∧ rest <+: tail := by
  cases pending with
  | nil =>
    rcases alphabet with rfl|rfl|rfl|rfl
    · exact ⟨[],by simp [choices],List.nil_prefix⟩
    · exact ⟨[],by simp [choices],List.nil_prefix⟩
    · exact ⟨[],by simp [choices],List.nil_prefix⟩
    · obtain ⟨xs,codes,fit⟩:=payer rfl
      refine ⟨xs,?_,fit⟩
      apply List.mem_append.mpr (Or.inr ?_)
      exact List.mem_map.mpr ⟨'A'::xs,codes,rfl⟩
  | cons x xs =>
    obtain ⟨rfl,keep⟩:=List.cons_prefix_cons.mp pre
    exact ⟨xs,by simp [choices],keep⟩

theorem actual_choice {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (i : Fin N) (pending : List Char) (pre : pending <+: annotation u i.val (N-i.val)) :
    ∃ rest, (letter u i.val,rest)∈choices pending ∧ rest <+: annotation u (i.val+1) (N-(i.val+1)) := by
  classical
  have length : N-i.val=1+(N-(i.val+1)) := by have := i.isLt; omega
  rw [length,annotation_add] at pre
  have single : annotation u i.val 1=[letter u i.val] := by simp [annotation]
  rw [single,List.singleton_append] at pre
  refine choice_from_tape ?_ pre ?_
  · by_cases p : i∈recaman_two_vacancy_payers u
    · simp [letter,i.isLt,p]
    · have raw:=tags_alpha u i.val 1 (tag u i.val) (by simp [tags_one])
      simp only [letter,dif_pos i.isLt,if_neg p]
      simp only [ShallowTag.alphabet,List.mem_cons,List.not_mem_nil,or_false] at raw
      tauto
  · intro mark
    have pd : i∈recaman_two_vacancy_payers u := by
      by_contra no
      have raw:=tags_alpha u i.val 1 (tag u i.val) (by simp [tags_one])
      simp [letter,i.isLt,no] at mark
      simp [ShallowTag.alphabet,mark] at raw
    obtain ⟨t,it,code⟩:=every_payer_starts_code u hu i pd
    have lt : i.val<t.val := it
    have len : t.val+1-i.val=1+(t.val-i.val) := by omega
    change annotation u i.val (t.val+1-i.val)∈payCodes at code
    rw [len,annotation_add,single,List.singleton_append,mark] at code
    refine ⟨_,code,?_⟩
    have ln : N-(i.val+1)=(t.val-i.val)+(N-(t.val+1)) := by have := t.isLt; omega
    rw [ln,annotation_add]
    exact List.prefix_append _ _

theorem tail_is_safe {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (a k : ℕ)
    {xs : List Char} (bd : a+k≤ N) (pre : xs <+: annotation u (a+k) (N-(a+k))) :
    safeTail (tags u a k).reverse xs=true := by
  induction xs generalizing k with
  | nil => rfl
  | cons c cs ih =>
    have plen:=pre.length_le
    simp [annotation] at plen
    have room : a+k<N := by omega
    have len : N-(a+k)=1+(N-(a+(k+1))) := by omega
    rw [len,annotation_add] at pre
    have single : annotation u (a+k) 1=[letter u (a+k)] := by simp [annotation]
    rw [single,List.singleton_append] at pre
    obtain ⟨rfl,p⟩:=List.cons_prefix_cons.mp pre
    rw [show a+k+1=a+(k+1) by omega] at p
    have stepR : (tags u a (k+1)).reverse=project (letter u (a+k))::(tags u a k).reverse := by
      rw [tags_add,tags_one,List.reverse_append,projected_letter u hu]; rfl
    simp only [safeTail,←stepR,permitted_tags u hu a (k+1) (by omega),Bool.true_and]
    exact ih (k+1) (by omega) p

end RecamanResidualCode

namespace RecamanResidualCode
open RecamanPairSearch ShallowFrontier ShallowTag

noncomputable def freeBetween {N : ℕ} (u : Fin (N+1) → ℤ) (lo hi : ℕ) : Finset (Fin N) := by
  classical
  exact ((finite_walk_down_steps u) \ (recaman_shallow_witness_targets u).image
    (recaman_shallow_area_assignment u)).filter (fun d => lo≤ d.val ∧ d.val<hi)

theorem mem_between {N : ℕ} {u : Fin (N+1) → ℤ} {lo hi : ℕ} {i : Fin N} :
    i∈freeBetween u lo hi ↔ free u i ∧ lo≤ i.val ∧ i.val<hi := by
  classical
  simp only [freeBetween,Finset.mem_filter,Finset.mem_sdiff,free]

theorem between_count {N : ℕ} (u : Fin (N+1) → ℤ) (i j : ℕ) (bound : i+j≤ N) :
    vacancies u i j=(freeBetween u i (i+j)).card := by
  let x : Fin (N+1):=⟨i,by omega⟩
  let y : Fin (N+1):=⟨i+j,by omega⟩
  have same:=recaman_interval_unreserved_descent_count u x y (by change i≤ i+j; omega)
  change vacancies u i (i+j-i)=(freeBetween u i (i+j)).card at same
  rwa [Nat.add_sub_cancel_left] at same

def startsFree {α : Type*} [LinearOrder α] (prev : Bool) (P A : Finset α) : Prop :=
  prev=true → ∀ d∈A, (∀ e∈A,d≤ e) → d∉P

theorem interval_separation {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (lo hi : ℕ)
    (d : Fin N) (hd : d∈freeBetween u lo hi) (e : Fin N) (he : e∈freeBetween u lo hi)
    (de : d<e) (none : ∀ i∈freeBetween u lo hi,d< i → i<e → False) :
    ¬(d∈recaman_two_vacancy_payers u ∧ e∈recaman_two_vacancy_payers u) := by
  obtain ⟨_,ld,_⟩:=mem_between.mp hd
  obtain ⟨fe,_,eh⟩:=mem_between.mp he
  apply payers_separated u hu d e de fe
  intro i di ie fi
  exact none i (mem_between.mpr ⟨fi,ld.trans di.le,(show i.val<e.val from ie).trans eh⟩) di ie

theorem interval_density {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (lo n : ℕ) (bd : lo+n≤ N) (prev : Bool)
    (start : startsFree prev (recaman_two_vacancy_payers u) (freeBetween u lo (lo+n))) :
    2*(n:ℤ) ≤ 23+10*((2*((freeBetween u lo (lo+n)) \ recaman_two_vacancy_payers u).card+
        (if prev then 0 else 1):ℕ):ℤ) + 5*(ShallowFrontier.H u (lo+n)-ShallowFrontier.H u lo) := by
  have bound:=separated_budget _ _ prev (interval_separation u hu lo (lo+n)) start
  have den:=recaman_sharp_tagged_interval_density u hu lo n bd
  rw [between_count u lo n bd] at den
  omega

def advancePrevious (c : Char) (prev : Bool) :=
  if c=='U' then false else if c=='A' then true else prev

theorem interval_advance {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (i : Fin N) (hi : ℕ) (live : i.val<hi) (prev : Bool)
    (start : startsFree prev (recaman_two_vacancy_payers u) (freeBetween u i.val hi)) :
    let c:=letter u i.val
    let next:=freeBetween u (i.val+1) hi
    let P:=recaman_two_vacancy_payers u
    let left:=((freeBetween u i.val hi) \ P).card
    (c=='U' && left==0)=false ∧ (c=='A' && prev)=false ∧
      (next \ P).card=(if c=='U' then left-1 else left) ∧ startsFree (advancePrevious c prev) P next := by
  classical
  let A:=freeBetween u i.val hi
  let P:=recaman_two_vacancy_payers u
  let B:=freeBetween u (i.val+1) hi
  have eq : B=A.erase i := by
    ext d
    simp only [B,A,mem_between,Finset.mem_erase]
    constructor
    · rintro ⟨f,lo,h⟩
      exact ⟨fun e => by subst d; omega,f,by omega,h⟩
    · rintro ⟨ne,f,lo,h⟩
      have dif : d.val≠i.val := fun eq => ne (Fin.ext eq)
      exact ⟨f,by omega,h⟩
  have diffEq : B \ P=(A \ P).erase i := by ext d; simp [eq]; tauto
  have atMin (d : Fin N) (inA : d∈A) : i≤ d := (mem_between.mp inA).2.1
  by_cases pd : i∈P
  · have mark : letter u i.val='A' := by simp [letter,i.isLt,show i∈recaman_two_vacancy_payers u from pd]
    have raw:=payer_free u hu i pd
    have inside : i∈A := mem_between.mpr ⟨raw,le_rfl,live⟩
    have prev0 : prev=false := by
      cases prev with
      | false => rfl
      | true => exact (start rfl i inside atMin pd).elim
    have spent : i∉A \ P := fun h => (Finset.mem_sdiff.mp h).2 pd
    have same : B \ P=A \ P := by rw [diffEq,Finset.erase_eq_of_notMem spent]
    have future : startsFree true P B := by
      intro _ d hd low dp
      have di := (mem_between.mp hd).2.1
      have id : i<d := by change i.val<d.val; omega
      have hdA : d∈A := Finset.mem_of_mem_erase (eq ▸ hd)
      apply interval_separation u hu i.val hi i inside d hdA id _ ⟨pd,dp⟩
      intro x hx ix xd
      have xb : x∈B := by rw [eq]; exact Finset.mem_erase.mpr ⟨ix.ne.symm,hx⟩
      exact xd.not_ge (low x xb)
    simpa [mark,prev0,advancePrevious,A,B,P,same] using And.intro (congrArg Finset.card same) future
  · have unmarked : letter u i.val=tag u i.val := by
      simp [letter,i.isLt,show i∉recaman_two_vacancy_payers u from pd]
    have notA : tag u i.val≠'A' := by
      have yes:=tags_alpha u i.val 1 (tag u i.val) (by simp [tags_one])
      simp only [ShallowTag.alphabet,List.mem_cons,List.not_mem_nil,or_false] at yes
      rcases yes with h|h|h <;> simp [h]
    by_cases freeI : free u i
    · have tagU:=(tag_free_iff u hu i).mpr freeI
      have keep : i∈A \ P := Finset.mem_sdiff.mpr ⟨mem_between.mpr ⟨freeI,le_rfl,live⟩,pd⟩
      have pos := Finset.card_pos.mpr (show (A \ P).Nonempty from ⟨i,keep⟩)
      have smaller : (B \ P).card=(A \ P).card-1 := by rw [diffEq,Finset.card_erase_of_mem keep]
      simp [unmarked,tagU,advancePrevious,startsFree,show ((A \ P).card==0)=false by simp [Nat.ne_of_gt pos],
        show ((freeBetween u i.val hi \ recaman_two_vacancy_payers u).card==0)=false by simpa [A,P] using (show ((A \ P).card==0)=false by simp [Nat.ne_of_gt pos])]
      exact smaller
    · have notU : tag u i.val≠'U' := fun h => freeI ((tag_free_iff u hu i).mp h)
      have missed : i∉A := fun h => freeI (mem_between.mp h).1
      have same : B=A := by rw [eq,Finset.erase_eq_of_notMem missed]
      change freeBetween u (i.val+1) hi=freeBetween u i.val hi at same
      simpa [unmarked,notU,notA,advancePrevious,same] using start

end RecamanResidualCode

set_option maxRecDepth 16384

namespace RecamanResidualCode
open RecamanPairSearch ShallowFrontier ShallowTag

theorem residual_window_data {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (t : Fin N)
    (hit : t∈finite_walk_witnessed_up_steps u) (deep : t∉recaman_shallow_witness_targets u)
    (s : Fin (N+1)) (w : finite_walk_witness u s t) (latest : ∀ k, finite_walk_witness u k t → k≤ s) :
    let a:=s.val
    let L:=t.val-a
    let X:=actual u a
    let P:=recaman_two_vacancy_payers u
    (∀ k r, k+r=L → ∀ prev, startsFree prev P (freeBetween u (a+k) t.val) →
      possible r (X k) (((freeBetween u (a+k) t.val) \ P).card) prev=true) ∧
    (∀ k,0< k → k≤ L → childLive (X k)=true) ∧ terminal (X L)=true ∧ letter u (a+L)='+' := by
  classical
  let a := s.val
  let L := t.val-a
  let X := actual u a
  have st : a< t.val := w.1
  have endEq : a+L=t.val := by dsimp [L]; omega
  have bd : a+L≤ N := by have := t.isLt; omega
  have ws : point N a=s := point_index s
  have wt : point N (a+L)=t.castSucc := by rw [endEq,point_cast]
  have ht : ShallowFrontier.H u (a+L)=ShallowFrontier.H u a+1 := by simpa only [ShallowFrontier.H,ws,wt] using w.2.1
  have atEnd : ShallowFrontier.F u (ShallowFrontier.H u a) (a+L)=ShallowFrontier.F u (ShallowFrontier.H u a) a-1 := by
    simp only [ShallowFrontier.F,ShallowFrontier.H,ws,wt]
    rw [recaman_level_area_difference u (u s) w.1.le,w.2.2]; omega
  have xy (k : ℕ) (kl : k≤ L) : (X k).height=ShallowFrontier.H u (a+k)-ShallowFrontier.H u a ∧
      (X k).area=ShallowFrontier.F u (ShallowFrontier.H u a) (a+k)-ShallowFrontier.F u (ShallowFrontier.H u a) a := by
    obtain ⟨_,hx,ax,_,_,_⟩ := actual_data u hu a k (by omega)
    obtain ⟨h,aEq⟩ := track_xy u hu a 0 k (by omega)
    exact ⟨hx.trans h,ax.trans aEq⟩
  have fits (k r : ℕ) (sum : k+r=L) (prev : Bool)
      (bound : startsFree prev (recaman_two_vacancy_payers u) (freeBetween u (a+k) t.val)) :
      possible r (X k) ((freeBetween u (a+k) t.val \ recaman_two_vacancy_payers u).card) prev=true := by
    have sig : sigRev ((segment u (a+k) r).reverse++(segment u a k).reverse)=(1,-1) := by
      rw [←List.reverse_append,←seg_add,sum,observe u hu a L bd,ht,atEnd]
      apply Prod.ext <;> dsimp <;> omega
    have mom := remainingMoment_true (segment u a k).reverse (segment u (a+k) r).reverse sig
    rw [List.length_reverse,seg_len,observe u hu a k (by omega)] at mom
    obtain ⟨h,aEq⟩ := xy k (by omega)
    change remainingMoment r (ShallowFrontier.H u (a+k)-ShallowFrontier.H u a) (ShallowFrontier.F u (ShallowFrontier.H u a) (a+k)-ShallowFrontier.F u (ShallowFrontier.H u a) a)=true at mom
    have ed : a+k+r=t.val := by omega
    have den:=interval_density u hu (a+k) r (by omega) prev (by rwa [ed])
    rw [ed,←endEq,ht] at den
    apply Bool.and_eq_true_iff.mpr
    refine ⟨by rwa [h,aEq],decide_eq_true ?_⟩
    rw [←endEq]
    omega
  have alive (k : ℕ) (pos : 0< k) (kl : k≤ L) : childLive (X k)=true := by
    have rev:=(actual_data u hu a k (by omega)).1
    change (X k).rev=_ at rev
    obtain ⟨h,aEq⟩ := xy k kl
    let z := point N (a+k)
    have zv : z.val=a+k := point_val (by omega)
    have sz : s< z := by change a< z.val; omega
    have zt : z≤ t.castSucc := by change z.val≤ t.val; omega
    have no := latest_no_duplicate u s t w latest z sz zt
    have nodup : ¬ ((X k).height=0 ∧ (X k).area=0) := by
      rintro ⟨hw,aw⟩
      apply no
      have ue : ShallowFrontier.H u (a+k)=ShallowFrontier.H u a := by omega
      have ae : ShallowFrontier.F u (ShallowFrontier.H u a) (a+k)=ShallowFrontier.F u (ShallowFrontier.H u a) a := by omega
      simpa only [ShallowFrontier.H,ShallowFrontier.F,ws,z] using And.intro ue ae
    have allowed:=permitted_tags u hu a k (by omega)
    simp [childLive,rev,allowed] <;> tauto
  obtain ⟨rev,_,_,_,drop,_⟩ := actual_data u hu a L bd
  change (X L).rev=_ at rev
  change (X L).draw=_ at drop
  have dropThree : 3≤ (X L).draw := by
    by_contra! low
    apply deep
    refine Finset.mem_filter.mpr ⟨hit,s,w,latest,?_⟩
    intro i j si ij jt
    let k := i.val-a
    let q := j.val-a
    have si' : a≤ i.val := si
    have ij' : i.val≤ j.val := ij
    have jt' : j.val≤ t.val := jt
    have ki : a+k=i.val := by dsimp [k]; omega
    have qj : a+q=j.val := by dsimp [q]; omega
    have d := (draw_facts u a 0 L).1 k q (by omega) (by omega)
    have xk := (track_xy u hu a 0 k (by omega)).1
    have xq := (track_xy u hu a 0 q (by omega)).1
    rw [ki] at xk
    rw [qj] at xq
    simp only [ShallowFrontier.H,point_index] at xk xq
    omega
  have finalUp : tag u (a+L)='+' := by
    have h := (Finset.mem_filter.mp hit).2.1
    rw [endEq]
    simp [tag,signAt,ShallowFrontier.H,point_cast,point_succ,h]
  have full : tags u a (L+1)=tags u a L++['+'] := by rw [tags_add,tags_one,finalUp]
  have endOk := permitted_tags u hu a (L+1) (by have := t.isLt; omega)
  rw [full,List.reverse_append] at endOk
  change permitted ('+'::(tags u a L).reverse)=true at endOk
  obtain ⟨lastH,lastA⟩ := xy L le_rfl
  have one : (X L).height=1 := by omega
  have neg : (X L).area= -1 := by omega
  have terminalX : terminal (X L)=true := by simp [terminal,one,neg,dropThree,rev,endOk]
  have projected:=projected_letter u hu (a+L)
  rw [finalUp] at projected
  have unmarked : letter u (a+L)≠'A' := by intro e; rw [e] at projected; contradiction
  exact ⟨fits,alive,terminalX,by simpa [project,unmarked] using projected⟩

end RecamanResidualCode

namespace RecamanResidualCode
open RecamanPairSearch ShallowFrontier ShallowTag

theorem latest_between {N : ℕ} (u : Fin (N+1) → ℤ) (s : Fin (N+1)) (t : Fin N)
    (w : finite_walk_witness u s t) (latest : ∀ z,finite_walk_witness u z t → z≤ s) :
    freeBetween u s.val t.val=recaman_deep_free_window_descents u t := by
  classical
  ext i
  rw [mem_between]
  constructor
  · rintro ⟨f,lo,hi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr f,hi,fun z wz => (latest z wz).trans lo⟩
  · intro h
    obtain ⟨f,hi,lo⟩:=Finset.mem_filter.mp h
    exact ⟨Finset.mem_sdiff.mp f,lo s w,hi⟩

theorem residual_traverse {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (t : Fin N)
    (hit : t∈finite_walk_witnessed_up_steps u) (deep : t∉recaman_shallow_witness_targets u)
    (s : Fin (N+1)) (w : finite_walk_witness u s t) (latest : ∀ k, finite_walk_witness u k t → k≤ s)
    (large : 3≤(recaman_deep_free_window_descents u t).card)
    (two : (recaman_deep_free_window_descents u t \ recaman_two_vacancy_payers u).card=2) :
    follows (t.val-s.val) root [] [] 2 false
      (afterFirstFree (annotation u s.val (t.val-s.val+1))) := by
  classical
  let a:=s.val
  let L:=t.val-a
  let X:=actual u a
  let A:=fun k => freeBetween u (a+k) t.val
  let P:=recaman_two_vacancy_payers u
  let out:=afterFirstFree (annotation u a (L+1))
  have st : a<t.val := w.1
  have endEq : a+L=t.val := by dsimp [L]; omega
  have bd : a+L<N := by rw [endEq]; exact t.isLt
  obtain ⟨fits,alive,ended,untag⟩:=residual_window_data u hu t hit deep s w latest
  change (∀ k r, k+r=L → ∀ prev,startsFree prev P (A k) →
    possible r (X k) ((A k \ P).card) prev=true) at fits
  change (∀ k,0< k → k≤ L → childLive (X k)=true) at alive
  change terminal (X L)=true at ended
  change letter u (a+L)='+' at untag
  have first : A 0=recaman_deep_free_window_descents u t := by
    simpa only [A,Nat.add_zero,a] using latest_between u s t w latest
  have endCount : 3≤(X L).unused := by
    have q:=(actual_data u hu a L bd.le).2.2.2.2.2
    change (X L).unused=vacancies u a L at q
    rw [q,latest_vacancies u t s w latest]
    exact large
  have annStep (k : ℕ) : annotation u a (k+1)=annotation u a k++[letter u (a+k)] := by
    rw [annotation_add]; simp [annotation]
  have tagPlus : tag u (a+L)='+' := by
    rw [←projected_letter u hu,untag]; rfl
  have finishPending (pending : List Char) (pre : pending <+: annotation u (a+L) (N-(a+L))) :
      fitsTerminal ('+'::(X L).rev) pending=true := by
    cases pending with
    | nil => rfl
    | cons c cs =>
      rw [show N-(a+L)=1+(N-(a+(L+1))) by omega,annotation_add] at pre
      have head : annotation u (a+L) 1=['+'] := by simp [annotation,untag]
      rw [head,List.singleton_append] at pre
      obtain ⟨rfl,rest⟩:=List.cons_prefix_cons.mp pre
      have stepR : (tags u a (L+1)).reverse='+'::(X L).rev := by
        have raw:=(actual_data u hu a L bd.le).1
        change (X L).rev=_ at raw
        rw [tags_add,tags_one,tagPlus,List.reverse_append,raw]; rfl
      change safeTail ('+'::(X L).rev) cs=true
      rw [←stepR]
      apply tail_is_safe u hu a (L+1) (by omega)
      simpa only [Nat.add_assoc] using rest
  have walk (r k : ℕ) (sum : k+r=L) (prev : Bool) (pending : List Char)
      (pre : pending <+: annotation u (a+k) (N-(a+k))) (start : startsFree prev P (A k)) :
      follows r (X k) (annotation u a k).reverse pending ((A k \ P).card) prev out := by
    induction r generalizing k prev pending with
    | zero =>
      have kEq : k=L := by omega
      subst k
      have empty : A L=∅ := by
        ext i
        simp [A,mem_between,endEq] <;> omega
      have count : (A L \ P).card=0 := by simp [empty]
      rw [count]
      have output : out=afterFirstFree ('+'::(annotation u a L).reverse).reverse := by
        simp [out,annStep,untag]
      rw [output]
      exact follows.finish _ _ _ _ ended endCount (finishPending pending pre)
    | succ r ih =>
      let i : Fin N:=⟨a+k,by omega⟩
      let c:=letter u i.val
      have ai : a+k+1=a+(k+1) := by omega
      obtain ⟨rest,choice,fitRest⟩:=actual_choice u hu i pending pre
      have hits:=interval_advance u hu i t.val (by change a+k<t.val; omega) prev start
      change (c=='U' && (A k \ P).card==0)=false ∧ (c=='A' && prev)=false ∧
        (freeBetween u (a+k+1) t.val \ P).card=(if c=='U' then (A k \ P).card-1 else (A k \ P).card) ∧
        startsFree (advancePrevious c prev) P (freeBetween u (a+k+1) t.val) at hits
      rw [ai] at hits
      rcases hits with ⟨fuel,sep,qty,next⟩
      have eqX : step (X k) (project c)=X (k+1) := by rw [show project c=tag u (a+k) from projected_letter u hu i.val]; exact (actual_succ u a k).symm
      have rev : c::(annotation u a k).reverse=(annotation u a (k+1)).reverse := by rw [annStep,List.reverse_append]; rfl
      apply follows.next (c,rest) (fits _ _ sum prev start) choice fuel sep
      · rw [eqX]; exact alive (k+1) (by omega) (by omega)
      · rw [eqX,rev,←qty]
        apply ih (k+1) (by omega) (advancePrevious c prev) rest _ next
        change rest <+: annotation u (a+k+1) (N-(a+k+1)) at fitRest
        simpa only [ai] using fitRest
  have rootPath:=walk L 0 (by omega) false [] (List.nil_prefix) (by simp [startsFree])
  have hroot : X 0=RecamanPairSearch.root := by simp [X,actual,tags,scan]
  change follows L RecamanPairSearch.root [] [] 2 false out
  simpa [hroot,annotation,first,P,two] using rootPath

end RecamanResidualCode

namespace RecamanResidualCode
open RecamanPairSearch ShallowFrontier

theorem letter_U {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (d : Fin N) :
    letter u d.val='U' ↔ free u d ∧ d∉recaman_two_vacancy_payers u := by
  classical
  by_cases pd : d∈recaman_two_vacancy_payers u <;> simp [letter,d.isLt,pd,tag_free_iff u hu d]

theorem trim_annotation {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (s : Fin (N+1)) (t d : Fin N)
    (w : finite_walk_witness u s t) (latest : ∀ i,finite_walk_witness u i t → i≤ s)
    (hd : d∈recaman_deep_free_window_descents u t \ recaman_two_vacancy_payers u)
    (least : ∀ e∈recaman_deep_free_window_descents u t \ recaman_two_vacancy_payers u,d≤ e) :
    afterFirstFree (annotation u s.val (t.val-s.val+1))=RecamanGapCode.piece (letter u) d.val t.val := by
  classical
  rw [←latest_between u s t w latest] at hd least
  obtain ⟨df,dnp⟩:=Finset.mem_sdiff.mp hd
  obtain ⟨fr,sd,dt⟩:=mem_between.mp df
  let k:=d.val-s.val
  let n:=t.val+1-d.val
  have sk : s.val+k=d.val := by dsimp [k]; omega
  have kn : k+n=t.val-s.val+1 := by dsimp [k,n]; omega
  have pos : 0<n := by dsimp [n]; omega
  have none (c : Char) (hc : c∈annotation u s.val k) : (c != 'U')=true := by
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hc
    have ik:=List.mem_range.mp hi
    let e : Fin N:=⟨s.val+i,by have := d.isLt; omega⟩
    have ne : letter u e.val≠'U' := by
      intro paid
      obtain ⟨f,np⟩:=(letter_U u hu e).mp paid
      have mem : e∈freeBetween u s.val t.val \ recaman_two_vacancy_payers u :=
        Finset.mem_sdiff.mpr ⟨mem_between.mpr ⟨f,by change s.val≤ s.val+i; omega,by change s.val+i<t.val; omega⟩,np⟩
      have after:=least e mem
      change d.val≤ s.val+i at after
      omega
    exact bne_iff_ne.mpr ne
  have head : annotation u d.val n='U'::annotation u (d.val+1) (n-1) := by
    (conv_lhs => rw [show n=1+(n-1) by omega,annotation_add,show annotation u d.val 1=['U'] by
      simp [annotation,(letter_U u hu d).mpr ⟨fr,dnp⟩]]) <;> rfl
  rw [←kn,annotation_add,sk]
  unfold afterFirstFree
  rw [List.dropWhile_append_of_pos none]
  change (annotation u d.val n).dropWhile (fun c => c != 'U')=annotation u d.val n
  rw [head]; rfl

theorem classified_residual (all_roots : ∀ n∈lags, check n RecamanPairSearch.root [] [] 2 false=true) : primitiveProperty := by
  classical
  intro N u hu t ht large
  dsimp only
  intro two d hd least
  obtain ⟨hit,deep⟩:=Finset.mem_sdiff.mp ht
  obtain ⟨j,wj⟩:=(Finset.mem_filter.mp hit).2.2
  let Z:=Finset.univ.filter (fun s => finite_walk_witness u s t)
  have nz : Z.Nonempty:=⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,wj⟩⟩
  let s:=Z.max' nz
  have wit : finite_walk_witness u s t:=(Finset.mem_filter.mp (Finset.max'_mem _ nz)).2
  have late (i) (h : finite_walk_witness u i t) : i≤ s :=
    Finset.le_max' Z i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have lag:=(residual_lag u hu t s wit late two).2
  have classified:=accepts (residual_traverse u hu t hit deep s wit late large two) (all_roots _ lag)
  rwa [trim_annotation u hu s t d wit late hd least] at classified

end RecamanResidualCode

namespace RecamanResidualCode
theorem root3 : check 3 RecamanPairSearch.root [] [] 2 false=true := by
  set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in decide +kernel

theorem root7 : check 7 RecamanPairSearch.root [] [] 2 false=true := by
  set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in decide +kernel

theorem root11 : check 11 RecamanPairSearch.root [] [] 2 false=true := by
  set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in decide +kernel

theorem root15 : check 15 RecamanPairSearch.root [] [] 2 false=true := by
  set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in decide +kernel

theorem root19 : check 19 RecamanPairSearch.root [] [] 2 false=true := by
  set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in decide +kernel

end RecamanResidualCode

namespace RecamanResidualCode
theorem root23 : check 23 RecamanPairSearch.root [] [] 2 false=true := by
  set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in decide +kernel

theorem root27 : check 27 RecamanPairSearch.root [] [] 2 false=true := by
  set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in decide +kernel

theorem root31 : check 31 RecamanPairSearch.root [] [] 2 false=true := by
  set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in decide +kernel

end RecamanResidualCode

namespace RecamanResidualCode
theorem root35 : check 35 RecamanPairSearch.root [] [] 2 false=true := by
  set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in decide +kernel

theorem root39 : check 39 RecamanPairSearch.root [] [] 2 false=true := by
  set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in decide +kernel

end RecamanResidualCode

namespace RecamanResidualCode
theorem all_roots (n : ℕ) (h : n∈lags) : check n RecamanPairSearch.root [] [] 2 false=true := by
  simp only [lags,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact root3
  · exact root7
  · exact root11
  · exact root15
  · exact root19
  · exact root23
  · exact root27
  · exact root31
  · exact root35
  · exact root39
end RecamanResidualCode

theorem recaman_after_peeling_pair_expansion : recaman_after_peeling_pair_property := RecamanResidualCode.residual_pair recaman_rigid_peeling (RecamanResidualCode.classified_residual RecamanResidualCode.all_roots)

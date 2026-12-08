import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanRigidPeelingProperty
import AFTD.Kb.Tcs.RecamanTwoDeepWindowExpansion
import AFTD.Kb.Tcs.FinitePrefixCodeReservesLastDescent
import AFTD.Kb.Tcs.RecamanShallowTaggedFactorExclusions
import AFTD.Kb.Tcs.RecamanDeepTwoVacancyWordCertificate
import AFTD.Kb.Tcs.RecamanDeepWindowTwoUnreservedDescents
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.RecamanLocalShallowChargeDensity
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.RecamanShallowChargeFactorExclusions
import AFTD.Kb.Tcs.RecamanShallowChargeIsLatestWitness
import AFTD.Kb.Tcs.RecamanFloorAreaCharge
import AFTD.Kb.Tcs.RecamanLevelArea
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.RecamanFreeWindowHasTwo
import AFTD.Kb.Tcs.RecamanTwoVacancyPayers
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanWitnessLengthModFour
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.RecamanDeepFreeWindowDescents
import AFTD.Kb.Tcs.CslibURMStateExt
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.NatSegment

/-!
# recaman_rigid_peeling

Topic: combinatorics   Node: 27be5d769c28

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §7.

Assign all two-vacancy deep targets their first free descent. Every remaining deep target still sees at least two available descents.
-/

set_option maxRecDepth 16384

namespace RecamanPairSearch
open ShallowFrontier ShallowTag

theorem death_recognized : ∀ p∈deathPatterns, ∃ i : Fin rules.size, (atRule i.val).word.toList=p := by
  have all : deathPatterns.all (fun p => (List.range rules.size).any (fun i => (atRule i).word.toList==p))=true := by
    set_option maxRecDepth 8192 in decide +kernel
  intro p hp
  obtain ⟨i,mem,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp all p hp)
  exact ⟨⟨i,List.mem_range.mp mem⟩,beq_iff_eq.mp yes⟩

theorem safe_alive (w : List Char) (hs : ShallowTag.safe w) : hasDeath w=false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨tail,ht,hit⟩ := List.any_eq_true.mp bad
  obtain ⟨p,hp,hit⟩ := List.any_eq_true.mp hit
  obtain ⟨part,extra,e,matchP⟩ := complete_prefix hit
  obtain ⟨j,hj⟩ := death_recognized p hp
  have a : part <+: tail := ⟨extra,e.symm⟩
  have b : tail <:+ w := (List.mem_tails _ _).mp ht
  have deny := hs j part (a.isInfix.trans b.isInfix)
  rw [hj,matchP] at deny
  exact Bool.noConfusion deny

theorem terminal_not_pending {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (a n : ℕ)
    (atEnd : a+n=N) : pending (tags u a n)=false := by
  classical
  apply Bool.eq_false_iff.mpr
  intro present
  obtain ⟨x,tail,props⟩ := List.any_eq_true.mp present
  have tailFull : tags u a n <:+ tags u 0 N := by
    refine ⟨tags u 0 a,?_⟩
    simpa only [Nat.zero_add,atEnd] using (tags_add u 0 a n).symm
  have sx := ((List.mem_tails _ _).mp tail).trans tailFull
  obtain ⟨xs,actualX⟩ := tags_suffix u x sx
  obtain ⟨p,miss⟩ := Bool.and_eq_true_iff.mp props
  have first : (tags u (N-x.length) x.length)[0]?=some 'P' := by rw [actualX]; exact beq_iff_eq.mp p
  obtain ⟨d,eq,paidD⟩ := tagged_paid u (N-x.length) x.length 0 first
  rw [Nat.add_zero] at eq
  have piece : bits x=segment u d.val x.length := by
    conv_lhs => rw [←actualX,tags_bits]
    rw [eq]
  change noFirstHit (bits x)=true at miss
  have nh : noFirstHit (segment u d.val x.length)=true := piece ▸ miss
  obtain ⟨t,ht,dt⟩ := Finset.mem_image.mp paidD
  have wit := (recaman_shallow_charge_is_latest_witness u hu t ht).1
  rw [dt] at wit
  have full : d.val+x.length=N := by omega
  exact no_first_hit u hu d.val x.length full.le d.isLt nh t (by rw [full]; exact t.isLt)
    (Finset.mem_filter.mp ht).1 (by simpa only [point_cast] using wit)

theorem rigid_of_blocked {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (a n : ℕ)
    (bd : a+n ≤ N) (ok : rigidOrBlocked (tags u a n)=true) : afterFirstFree (tags u a n)∈rigidCodes := by
  have alive := safe_alive _ (safe_tags u hu a n bd)
  rcases Bool.or_eq_true_iff.mp ok with left|right
  · rcases Bool.or_eq_true_iff.mp left with yes|no
    · exact List.contains_iff_mem.mp yes
    · rw [alive] at no; contradiction
  · obtain ⟨pendingNow,all⟩ := Bool.and_eq_true_iff.mp right
    by_cases ended : a+n=N
    · rw [terminal_not_pending u hu a n ended] at pendingNow
      contradiction
    · have h := tags_alpha u (a+n) 1 (tag u (a+n)) (by simp [tags_one])
      have alphabetEq : tag u (a+n)∈['+','P','U'] := by
        simp only [ShallowTag.alphabet,List.mem_cons,List.not_mem_nil,or_false] at h
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        tauto
      have died := List.all_eq_true.mp all _ alphabetEq
      have liveNext := safe_alive _ (safe_tags u hu a (n+1) (by omega))
      rw [tags_add,tags_one,died] at liveNext
      contradiction

theorem deep_primitive_rigid {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (t : Fin N) (hit : t∈finite_walk_witnessed_up_steps u) (deep : t∉recaman_shallow_witness_targets u)
    (s : Fin (N+1)) (w : finite_walk_witness u s t) (latest : ∀ z, finite_walk_witness u z t → z ≤ s)
    (two : vacancies u s.val (t.val-s.val) ≤ 2) :
    afterFirstFree (tags u s.val (t.val-s.val+1))∈rigidCodes := by
  have lt : s.val < t.val := w.1
  exact rigid_of_blocked u hu _ _ (by have := t.isLt; omega)
    (deep_primitive_word u hu t hit deep s w latest two).2

def fromSecondFree (w : List Char) := afterFirstFree (w.drop 1)

theorem rigid_two (c : List Char) (hc : c∈rigidCodes) : c.count 'U'=2 := by
  have h : rigidCodes.all (fun w => w.count 'U'==2)=true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp h c hc)

theorem rigid_nonoverlap (c : List Char) (hc : c∈rigidCodes) (d : List Char) (hd : d∈rigidCodes) :
    ¬ (fromSecondFree c <+: d ∨ d <+: fromSecondFree c) := by
  have cert : rigidCodes.all (fun w => rigidCodes.all (fun v =>
      decide (¬ (fromSecondFree w <+: v ∨ v <+: fromSecondFree w))))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp cert _ hc) _ hd)

theorem after_mono {x y : List Char} (pre : x <+: y) : afterFirstFree x <+: afterFirstFree y := by
  obtain ⟨z,rfl⟩ := pre
  induction x with
  | nil => simp [afterFirstFree]
  | cons c x ih =>
    by_cases letter : c='U'
    · simp [afterFirstFree,letter]
    · simpa [afterFirstFree,letter] using ih

end RecamanPairSearch

namespace RecamanPairSearch
open ShallowFrontier ShallowTag

theorem next_min {N : ℕ} (A : Finset (Fin N)) (two : 2 ≤ A.card)
    (d : Fin N) (hd : d∈A) (least : ∀ x∈A, d ≤ x) :
    ∃ e∈A.erase d, d < e ∧ ∀ f∈A.erase d, e ≤ f := by
  have card := Finset.card_erase_of_mem hd
  have non : (A.erase d).Nonempty := Finset.card_pos.mp (by omega)
  let e := (A.erase d).min' non
  have he := Finset.min'_mem (A.erase d) non
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp he
  exact ⟨e,he,lt_of_le_of_ne (least e mem) ne.symm,fun _ hx => Finset.min'_le _ _ hx⟩

theorem scan_unused (s : RecamanPairSearch.State) (w : List Char) :
    (scan s w).unused=s.unused+w.count 'U' := by
  induction w generalizing s with
  | nil => simp [scan]
  | cons c w ih =>
    rw [scan,ih]
    by_cases h : c='U'
    · subst c; simp [step,List.count_cons] <;> omega
    · simp [step,List.count_cons,h,Ne.symm h] <;> omega

theorem tagged_vacancies {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (a n : ℕ) (bd : a+n ≤ N) :
    (tags u a n).count 'U'=vacancies u a n := by
  have h := (actual_data u hu a n bd).2.2.2.2.2
  simpa only [actual,scan_unused,root,Nat.zero_add] using h

theorem second_piece {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (d e t : Fin N)
    (de : d < e) (et : e < t) (he : free u e)
    (gap : ∀ i : Fin N, d < i → i < e → ¬free u i) :
    fromSecondFree (tags u d.val (t.val+1-d.val))=tags u e.val (t.val+1-e.val) := by
  let m := e.val-(d.val+1)
  let n := t.val+1-e.val
  have de' : d.val < e.val := de
  have et' : e.val < t.val := et
  have dm : d.val+1+m=e.val := by dsimp [m]; omega
  have split : t.val+1-d.val=1+(m+n) := by dsimp [n]; omega
  have len : 0 < n := by dsimp [n]; omega
  have firstE := (tag_free_iff u hu e).mpr he
  have early (c : Char) (hc : c∈tags u (d.val+1) m) : (c != 'U')=true := by
    obtain ⟨j,mem,rfl⟩ := List.mem_map.mp hc
    have jm := List.mem_range.mp mem
    let i : Fin N := ⟨d.val+1+j,by have := e.isLt; omega⟩
    have impossible : tag u i.val≠'U' := by
      intro eq
      apply gap i (by change d.val < d.val+1+j; omega) (by change d.val+1+j < e.val; omega)
      exact (tag_free_iff u hu i).mp eq
    exact bne_iff_ne.mpr impossible
  have head : tags u e.val n='U'::tags u (e.val+1) (n-1) := by
    (conv_lhs => rw [show n=1+(n-1) by omega,tags_add,tags_one,firstE]) <;> rfl
  change fromSecondFree (tags u d.val (t.val+1-d.val))=tags u e.val n
  rw [split,tags_add,tags_one,tags_add,dm]
  change afterFirstFree (tags u (d.val+1) m++tags u e.val n)=tags u e.val n
  unfold afterFirstFree
  rw [List.dropWhile_append_of_pos early,head] <;> rfl

noncomputable def view {N : ℕ} (u : Fin (N+1) → ℤ) (d t : Fin N) : List Char :=
  RecamanGapCode.piece (tag u) d.val t.val

theorem small_view {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (t : Fin N)
    (hit : t∈finite_walk_witnessed_up_steps u) (deep : t∉recaman_shallow_witness_targets u)
    (small : (recaman_deep_free_window_descents u t).card ≤ 2) :
    ∃ d∈recaman_deep_free_window_descents u t, ∃ e∈recaman_deep_free_window_descents u t,
      d < e ∧ view u d t∈rigidCodes := by
  classical
  let A:=recaman_deep_free_window_descents u t
  have two : 2 ≤ A.card := recaman_free_window_has_two u hu t hit deep
  have ne : A.Nonempty := Finset.card_pos.mp (by omega)
  let d:=A.min' ne
  have hd : d∈A := Finset.min'_mem _ _
  have hdle (i : Fin N) (hi : i∈A) : d ≤ i := Finset.min'_le _ _ hi
  obtain ⟨e,he,de,_⟩ := next_min A two d hd hdle
  exact ⟨d,hd,e,(Finset.mem_erase.mp he).2,de,
    decode_min_by u hu t hit deep small d hd hdle rigidCodes (deep_primitive_rigid u hu t hit deep)⟩

end RecamanPairSearch

namespace RecamanPairSearch
open ShallowFrontier ShallowTag

theorem small_pair {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (t : Fin N)
    (hit : t∈finite_walk_witnessed_up_steps u) (deep : t∉recaman_shallow_witness_targets u)
    (card : (recaman_deep_free_window_descents u t).card=2) :
    ∃ d e : Fin N, d < e ∧ e < t ∧ recaman_deep_free_window_descents u t={d,e} ∧
      free u d ∧ free u e ∧ (∀ i : Fin N, d < i → i < e → ¬free u i) ∧
      view u d t∈rigidCodes ∧ fromSecondFree (view u d t)=view u e t := by
  classical
  obtain ⟨d,hd,e,he,de,c⟩ := small_view u hu t hit deep card.le
  let A:=recaman_deep_free_window_descents u t
  have sub : ({d,e} : Finset (Fin N))⊆A := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact hd
    · exact Finset.mem_singleton.mp h ▸ he
  have pair : A={d,e} := (Finset.eq_of_subset_of_card_le sub (by
    simpa [Finset.card_insert_of_notMem, de.ne,A,card] )).symm
  obtain ⟨fd,_,later⟩ := Finset.mem_filter.mp hd
  obtain ⟨fe,et,_⟩ := Finset.mem_filter.mp he
  have gap (i : Fin N) (di : d < i) (ie : i < e) : ¬free u i := by
    intro f
    have im : i∈A := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr f,ie.trans et,
      fun s hw => (later s hw).trans di.le⟩
    rw [pair] at im
    simp only [Finset.mem_insert,Finset.mem_singleton] at im
    rcases im with rfl|rfl <;> omega
  exact ⟨d,e,de,et,pair,Finset.mem_sdiff.mp fd,Finset.mem_sdiff.mp fe,gap,c,
    second_piece u hu d e t de et (Finset.mem_sdiff.mp fe) gap⟩

theorem views_comparable {N : ℕ} (u : Fin (N+1) → ℤ) (d a b : Fin N) :
    view u d a <+: view u d b ∨ view u d b <+: view u d a := by
  rcases le_total a b with h|h
  · exact Or.inl (RecamanGapCode.piece_prefix _ _ _ _ h)
  · exact Or.inr (RecamanGapCode.piece_prefix _ _ _ _ h)

end RecamanPairSearch

namespace RecamanPairSearch.Peel
open RecamanPairSearch ShallowFrontier

def viable (n : ℕ) (s : RecamanPairSearch.State) : Bool :=
  remainingMoment n s.height s.area &&
    decide (2*(n:ℤ) ≤ 19+26*(3-(s.unused:ℤ))+5*(1-s.height))

def aligned (s : RecamanPairSearch.State) : Bool :=
  let w := afterFirstFree s.rev.reverse
  rigidCodes.any (fun c => decide (w <+: c ∨ c <+: w))

def alive (s : RecamanPairSearch.State) : Bool :=
  decide (s.unused ≤ 3) && !(s.height==0 && s.area==0) && permitted s.rev && aligned s

def shape (remaining : ℕ) (s : RecamanPairSearch.State) (next : Char) : Bool :=
  decide (remaining=0 ↔ s.unused=2 ∧ next='U')

def check : ℕ → RecamanPairSearch.State → Bool
  | 0,s => ! (terminal s && s.unused==3)
  | n+1,s => !viable (n+1) s || alphabet.all (fun c =>
      let q := step s c
      !shape n s c || !alive q || check n q)

def lags : List ℕ := [3, 7, 11, 15, 19, 23, 27, 31, 35, 39, 43, 47, 51]

theorem root3 : check 3 RecamanPairSearch.root=true := by
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 32768 in decide +kernel

theorem root7 : check 7 RecamanPairSearch.root=true := by
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 32768 in decide +kernel

theorem root11 : check 11 RecamanPairSearch.root=true := by
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 32768 in decide +kernel

theorem root15 : check 15 RecamanPairSearch.root=true := by
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 32768 in decide +kernel

theorem root19 : check 19 RecamanPairSearch.root=true := by
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 32768 in decide +kernel

theorem root23 : check 23 RecamanPairSearch.root=true := by
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 32768 in decide +kernel

theorem root27 : check 27 RecamanPairSearch.root=true := by
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 32768 in decide +kernel

theorem root31 : check 31 RecamanPairSearch.root=true := by
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 32768 in decide +kernel

theorem root35 : check 35 RecamanPairSearch.root=true := by
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 32768 in decide +kernel

theorem root39 : check 39 RecamanPairSearch.root=true := by
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 32768 in decide +kernel

theorem root43 : check 43 RecamanPairSearch.root=true := by
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 32768 in decide +kernel

theorem root47 : check 47 RecamanPairSearch.root=true := by
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 32768 in decide +kernel

theorem root51 : check 51 RecamanPairSearch.root=true := by
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 32768 in decide +kernel

theorem all_roots (n : ℕ) (hn : n∈lags) : check n RecamanPairSearch.root=true := by
  simp only [lags,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact root43
  · exact root47
  · exact root51

def admissible (s : RecamanPairSearch.State) : List Char → Prop
  | [] => True
  | c::cs => viable (cs.length+1) s=true ∧ c∈RecamanPairSearch.alphabet ∧ shape cs.length s c=true ∧
    alive (step s c)=true ∧ admissible (step s c) cs

theorem reject (s : RecamanPairSearch.State) (w : List Char) (follow : admissible s w)
    (cert : check w.length s=true) : ¬(terminal (scan s w)=true ∧ (scan s w).unused=3) := by
  induction w generalizing s with
  | nil =>
    rintro ⟨finished,three⟩
    change terminal s=true at finished
    change s.unused=3 at three
    simp [check,finished,three] at cert
  | cons c w ih =>
    obtain ⟨feas,letter,sh,al,rest⟩ := follow
    simp only [List.length_cons,check,feas,Bool.not_true,Bool.false_or] at cert
    have child := List.all_eq_true.mp cert c letter
    simp only [sh,al,Bool.not_true,Bool.false_or] at child
    exact ih (step s c) rest child

theorem impossible (w : List Char) (length_ok : w.length∈lags)
    (follows : admissible RecamanPairSearch.root w) :
    ¬(terminal (scan RecamanPairSearch.root w)=true ∧ (scan RecamanPairSearch.root w).unused=3) :=
  reject _ _ follows (all_roots _ length_ok)

end RecamanPairSearch.Peel

namespace RecamanPairSearch
open ShallowFrontier ShallowTag

theorem payer_source {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (d : Fin N) (pay : d∈recaman_two_vacancy_payers u) :
    ∃ t∈finite_walk_witnessed_up_steps u \ recaman_shallow_witness_targets u,
      ∃ e : Fin N, d < e ∧ e < t ∧ recaman_deep_free_window_descents u t={d,e} ∧
      free u d ∧ free u e ∧ (∀ i : Fin N, d < i → i < e → ¬free u i) ∧
      view u d t∈rigidCodes ∧ fromSecondFree (view u d t)=view u e t := by
  classical
  obtain ⟨t,ht,mark⟩ := Finset.mem_biUnion.mp pay
  obtain ⟨mem,card⟩ := Finset.mem_filter.mp ht
  obtain ⟨a,b,ab,bt,pair,fa,fb,gap,code,last⟩ :=
    small_pair u hu t (Finset.mem_sdiff.mp mem).1 (Finset.mem_sdiff.mp mem).2 card
  let A:=recaman_deep_free_window_descents u t
  have ha : a∈A := by change a∈recaman_deep_free_window_descents u t; simp [pair]
  have non : A.Nonempty := ⟨a,ha⟩
  change d∈(if h : A.Nonempty then {A.min' h} else ∅) at mark
  have mark' : d=A.min' non := by simpa only [dif_pos non,Finset.mem_singleton] using mark
  have least := Finset.min'_le A a ha
  have hd : d∈A := mark' ▸ Finset.min'_mem A non
  change d∈recaman_deep_free_window_descents u t at hd
  rw [pair] at hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  have eq : d=a := hd.resolve_right (fun e => ab.not_ge (by rwa [←mark',e] at least))
  subst a
  exact ⟨t,mem,b,ab,bt,pair,fa,fb,gap,code,last⟩

theorem payers_separated {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (d e : Fin N) (dt : d < e) (fe : free u e) (gap : ∀ i : Fin N, d < i → i < e → ¬free u i) :
    ¬(d∈recaman_two_vacancy_payers u ∧ e∈recaman_two_vacancy_payers u) := by
  rintro ⟨a,b⟩
  obtain ⟨s,_,v,dv,_,_,_,fv,no,hc,tail⟩ := payer_source u hu d a
  obtain ⟨t,_,_,_,_,_,_,_,_,hc',_⟩ := payer_source u hu e b
  have eq : v=e := by
    rcases lt_trichotomy v e with h|h|h
    · exact (gap v dv h fv).elim
    · exact h
    · exact (no e dt h fe).elim
  subst v
  have bad := rigid_nonoverlap _ hc _ hc'
  rw [tail] at bad
  exact bad (views_comparable u e s t)

theorem peel_four_or_three {α : Type*} [LinearOrder α] (A P : Finset α) (size : 3 ≤ A.card)
    (sep : ∀ d∈A, ∀ e∈A, d < e → (∀ i∈A, d < i → i < e → False) → ¬(d∈P ∧ e∈P)) :
    2 ≤ (A \ P).card ∨ (A.card=3 ∧ ∃ d∈A, ∃ e∈A,
      d∈P ∧ e∈P ∧ (∀ x∈A,d ≤ x) ∧ ∀ x∈A,x ≤ e) := by
  classical
  let takeMin (B : Finset α) (non : B.Nonempty) := B.min' non
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  let d:=takeMin A hA
  have hd : d∈A := Finset.min'_mem _ _
  have dmin : ∀ x∈A,d ≤ x := fun _ h => Finset.min'_le _ _ h
  let B:=A.erase d
  have bcount : B.card=A.card-1 := Finset.card_erase_of_mem hd
  have hB : B.Nonempty := Finset.card_pos.mp (by omega)
  let b:=takeMin B hB
  have hb : b∈B := Finset.min'_mem _ _
  have bmin : ∀ x∈B,b ≤ x := fun _ h => Finset.min'_le _ _ h
  obtain ⟨bd,ba⟩ := Finset.mem_erase.mp hb
  have db := lt_of_le_of_ne (dmin b ba) bd.symm
  let C:=B.erase b
  have ccount : C.card=B.card-1 := Finset.card_erase_of_mem hb
  have hC : C.Nonempty := Finset.card_pos.mp (by omega)
  let c:=takeMin C hC
  have hc : c∈C := Finset.min'_mem _ _
  have cmin : ∀ x∈C,c ≤ x := fun _ h => Finset.min'_le _ _ h
  obtain ⟨cb,cb'⟩ := Finset.mem_erase.mp hc
  have ca := (Finset.mem_erase.mp cb').2
  have bc := lt_of_le_of_ne (bmin c cb') cb.symm
  have inB (x) (hx : x∈A) (dx : d < x) : x∈B := Finset.mem_erase.mpr ⟨dx.ne.symm,hx⟩
  have inC (x) (hx : x∈A) (bx : b < x) : x∈C := Finset.mem_erase.mpr ⟨bx.ne.symm,inB x hx (db.trans bx)⟩
  have noDB := sep d hd b ba db (fun x hx dx xb => xb.not_ge (bmin x (inB x hx dx)))
  have noBC := sep b ba c ca bc (fun x hx bx xc => xc.not_ge (cmin x (inC x hx bx)))
  have two (x y : α) (xy : x < y) (hx : x∈A) (hy : y∈A) (xp : x∉P) (yp : y∉P) :
      2 ≤ (A \ P).card := by
    change 1 < (A \ P).card
    rw [Finset.one_lt_card]
    exact ⟨x,Finset.mem_sdiff.mpr ⟨hx,xp⟩,y,Finset.mem_sdiff.mpr ⟨hy,yp⟩,xy.ne⟩
  by_cases big : 4 ≤ A.card
  · left
    let D:=C.erase c
    have dc : D.card=C.card-1 := Finset.card_erase_of_mem hc
    have non : D.Nonempty := Finset.card_pos.mp (by omega)
    let f:=takeMin D non
    have hf : f∈D := Finset.min'_mem _ _
    obtain ⟨fc,fc'⟩ := Finset.mem_erase.mp hf
    have fa := (Finset.mem_erase.mp (Finset.mem_erase.mp fc').2).2
    have cf := lt_of_le_of_ne (cmin f fc') fc.symm
    have noCF := sep c ca f fa cf (fun x hx cx xf =>
      xf.not_ge (Finset.min'_le D x (Finset.mem_erase.mpr ⟨cx.ne.symm,inC x hx (bc.trans cx)⟩)))
    by_cases dp : d∈P <;> by_cases cp : c∈P
    · exact two b f (bc.trans cf) ba fa (fun bp => noDB ⟨dp,bp⟩) (fun fp => noCF ⟨cp,fp⟩)
    · exact two b c bc ba ca (fun bp => noDB ⟨dp,bp⟩) cp
    · exact two d f ((db.trans bc).trans cf) hd fa dp (fun fp => noCF ⟨cp,fp⟩)
    · exact two d c (db.trans bc) hd ca dp cp
  · have three : A.card=3 := by omega
    by_cases bp : b∈P
    · exact Or.inl (two d c (db.trans bc) hd ca (fun dp => noDB ⟨dp,bp⟩) (fun cp => noBC ⟨bp,cp⟩))
    by_cases dp : d∈P
    · by_cases cp : c∈P
      · right
        refine ⟨three,d,hd,c,ca,dp,cp,dmin,?_⟩
        intro x hx
        by_contra! lt
        have e : x∈C.erase c := Finset.mem_erase.mpr ⟨lt.ne.symm,inC x hx (bc.trans lt)⟩
        have non := Finset.card_pos.mpr (show (C.erase c).Nonempty from ⟨x,e⟩)
        rw [Finset.card_erase_of_mem hc] at non
        omega
      · exact Or.inl (two b c bc ba ca bp cp)
    · exact Or.inl (two d b db hd ba dp bp)

end RecamanPairSearch

namespace RecamanPairSearch
open ShallowFrontier ShallowTag

theorem three_ending_after_last_free {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (t : Fin N) (hit : t∈finite_walk_witnessed_up_steps u) (deep : t∉recaman_shallow_witness_targets u)
    (s : Fin (N+1)) (w : finite_walk_witness u s t) (latest : ∀ z, finite_walk_witness u z t → z ≤ s)
    (three : vacancies u s.val (t.val-s.val)=3) (finalU : tag u (t.val-1)='U')
    (headCode : ∃ q∈rigidCodes, q <+: afterFirstFree (tags u s.val (t.val-s.val+1))) : False := by
  classical
  let a := s.val
  let L := t.val-a
  let X := actual u a
  have st : a < t.val := w.1
  have endEq : a+L=t.val := by dsimp [L]; omega
  have bd : a+L ≤ N := by have := t.isLt; omega
  have ws : point N a=s := point_index s
  have wt : point N (a+L)=t.castSucc := by rw [endEq,point_cast]
  have ht : ShallowFrontier.H u (a+L)=ShallowFrontier.H u a+1 := by simpa only [ShallowFrontier.H,ws,wt] using w.2.1
  have atEnd : ShallowFrontier.F u (ShallowFrontier.H u a) (a+L)=ShallowFrontier.F u (ShallowFrontier.H u a) a-1 := by
    simp only [ShallowFrontier.F,ShallowFrontier.H,ws,wt]
    rw [recaman_level_area_difference u (u s) w.1.le,w.2.2]; omega
  have xy (k : ℕ) (kl : k ≤ L) : (X k).height=ShallowFrontier.H u (a+k)-ShallowFrontier.H u a ∧
      (X k).area=ShallowFrontier.F u (ShallowFrontier.H u a) (a+k)-ShallowFrontier.F u (ShallowFrontier.H u a) a := by
    obtain ⟨_,hx,ax,_,_,_⟩ := actual_data u hu a k (by omega)
    obtain ⟨h,aEq⟩ := track_xy u hu a 0 k (by omega)
    exact ⟨hx.trans h,ax.trans aEq⟩
  have room (k r : ℕ) (sum : k+r=L) : (X k).unused+vacancies u (a+k) r ≤ 3 := by
    have c := (actual_data u hu a k (by omega)).2.2.2.2.2
    change (X k).unused = _ at c
    rw [c,←vacancies_add,sum]
    exact three.le
  have fits (k r : ℕ) (sum : k+r=L) : Peel.viable r (X k)=true := by
    have sig : sigRev ((segment u (a+k) r).reverse++(segment u a k).reverse)=(1,-1) := by
      rw [←List.reverse_append,←seg_add,sum,observe u hu a L bd,ht,atEnd]
      apply Prod.ext <;> dsimp <;> omega
    have mom := remainingMoment_true (segment u a k).reverse (segment u (a+k) r).reverse sig
    rw [List.length_reverse,seg_len,observe u hu a k (by omega)] at mom
    obtain ⟨h,aEq⟩ := xy k (by omega)
    change remainingMoment r (ShallowFrontier.H u (a+k)-ShallowFrontier.H u a) (ShallowFrontier.F u (ShallowFrontier.H u a) (a+k)-ShallowFrontier.F u (ShallowFrontier.H u a) a)=true at mom
    have den := recaman_interval_density_from_unreserved_descents u hu (a+k) r (by omega)
    rw [Nat.add_assoc,sum,ht] at den
    have remain := room k r sum
    apply Bool.and_eq_true_iff.mpr
    exact ⟨by rwa [h,aEq],decide_eq_true (by omega)⟩
  have total : (X L).unused=3 :=
    ((actual_data u hu a L bd).2.2.2.2.2).trans three
  have posL : 0 < L := by omega
  let last := L-1
  have endLast : last+1=L := by dsimp [last]; omega
  have prior : a+last=t.val-1 := by dsimp [last]; omega
  have lastX : (X last).unused=2 := by
    have eq := congrArg RecamanPairSearch.State.unused (actual_succ u a last)
    change (X (last+1)).unused=(X last).unused+(if tag u (a+last)='U' then 1 else 0) at eq
    rw [endLast,prior,finalU] at eq
    simp only [if_true] at eq
    omega
  have before (k : ℕ) (hk : k < L) : (X k).unused ≤ 2 := by
    have ka := (actual_data u hu a k (by omega)).2.2.2.2.2
    have la := (actual_data u hu a last (by omega)).2.2.2.2.2
    have sum := vacancies_add u a k (last-k)
    rw [show k+(last-k)=last by dsimp [last]; omega] at sum
    change (X k).unused=_ at ka
    change (X last).unused=_ at la
    omega
  have alignment (k : ℕ) (hk : k ≤ L) : Peel.aligned (X k)=true := by
    obtain ⟨q,qm,qpre⟩ := headCode
    have rev := (actual_data u hu a k (by omega)).1
    change (X k).rev=_ at rev
    have fullP : tags u a k <+: tags u a (L+1) := by
      conv_rhs => rw [show L+1=k+(L+1-k) by omega,tags_add]
      exact List.prefix_append _ _
    have ort := List.prefix_or_prefix_of_prefix (after_mono fullP) qpre
    apply List.any_eq_true.mpr
    refine ⟨q,qm,?_⟩
    simp only [rev,List.reverse_reverse,decide_eq_true_eq]
    exact ort
  have stillLive (k : ℕ) (pos : 0 < k) (kl : k ≤ L) : Peel.alive (X k)=true := by
    obtain ⟨rev,_,_,_,_,cnt⟩ := actual_data u hu a k (by omega)
    change (X k).rev=_ at rev
    have bound := room k (L-k) (by omega)
    have count : (X k).unused ≤ 3 := by omega
    obtain ⟨h,aEq⟩ := xy k kl
    let z := point N (a+k)
    have zv : z.val=a+k := point_val (by omega)
    have sz : s < z := by change a < z.val; omega
    have zt : z ≤ t.castSucc := by change z.val ≤ t.val; omega
    have no := latest_no_duplicate u s t w latest z sz zt
    have nodup : ¬ ((X k).height=0 ∧ (X k).area=0) := by
      rintro ⟨hw,aw⟩
      apply no
      have ue : ShallowFrontier.H u (a+k)=ShallowFrontier.H u a := by omega
      have ae : ShallowFrontier.F u (ShallowFrontier.H u a) (a+k)=ShallowFrontier.F u (ShallowFrontier.H u a) a := by omega
      simpa only [ShallowFrontier.H,ShallowFrontier.F,ws,z] using And.intro ue ae
    have allowed := permitted_tags u hu a k (by omega)
    have ok := alignment k kl
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,ok⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,by rwa [rev]⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true count,?_⟩
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    intro both
    obtain ⟨e1,e2⟩ := Bool.and_eq_true_iff.mp both
    exact nodup ⟨beq_iff_eq.mp e1,beq_iff_eq.mp e2⟩
  have follow (k r : ℕ) (sum : k+r=L) : Peel.admissible (X k) (tags u (a+k) r) := by
    induction r generalizing k with
    | zero => simp [tags,Peel.admissible]
    | succ r ih =>
      rw [show r+1=1+r by omega,tags_add,tags_one,List.singleton_append]
      have pos : a+k+1=a+(k+1) := by omega
      rw [pos]
      change Peel.viable ((tags u (a+(k+1)) r).length+1) (X k)=true ∧ tag u (a+k)∈RecamanPairSearch.alphabet ∧
        Peel.shape (tags u (a+(k+1)) r).length (X k) (tag u (a+k))=true ∧
        Peel.alive (step (X k) (tag u (a+k)))=true ∧ Peel.admissible (step (X k) (tag u (a+k))) (tags u (a+(k+1)) r)
      have stepX : step (X k) (tag u (a+k))=X (k+1) := (actual_succ u a k).symm
      rw [tags_len,stepX]
      have shapeOk : Peel.shape r (X k) (tag u (a+k))=true := by
        apply decide_eq_true
        constructor
        · rintro rfl
          have klast : k=last := by omega
          rw [klast,prior]
          exact ⟨lastX,finalU⟩
        · rintro ⟨two,letter⟩
          by_contra nz
          have cap := before (k+1) (by omega)
          have inc := congrArg RecamanPairSearch.State.unused (actual_succ u a k)
          change (X (k+1)).unused=(X k).unused+(if tag u (a+k)='U' then 1 else 0) at inc
          rw [two,letter] at inc
          simp only [if_true] at inc
          omega
      refine ⟨fits k (r+1) sum,?_,shapeOk,stillLive (k+1) (by omega) (by omega),ih (k+1) (by omega)⟩
      have mem := tags_alpha u (a+k) 1 (tag u (a+k)) (by simp [tags_one])
      simp only [ShallowTag.alphabet,RecamanPairSearch.alphabet,List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
      tauto
  have hlen := recaman_witness_lag_bound_unreserved_descents u hu s t w
  have mod := recaman_witness_length_mod_four N u hu s t w
  change L ≤ 12+13*vacancies u a L at hlen
  change L%4=3 at mod
  change vacancies u a L=3 at three
  have lag : L∈Peel.lags := by simp only [Peel.lags,List.mem_cons,List.not_mem_nil,or_false]; omega
  have stay := follow 0 L (by omega)
  have hroot : X 0=root := by simp [X,actual,tags,scan]
  rw [hroot,Nat.add_zero] at stay
  obtain ⟨rev,_,_,_,drop,_⟩ := actual_data u hu a L bd
  change (X L).rev=_ at rev
  change (X L).draw=_ at drop
  have dropThree : 3 ≤ (X L).draw := by
    by_contra! low
    apply deep
    refine Finset.mem_filter.mpr ⟨hit,s,w,latest,?_⟩
    intro i j si ij jt
    let k := i.val-a
    let q := j.val-a
    have si' : a ≤ i.val := si
    have ij' : i.val ≤ j.val := ij
    have jt' : j.val ≤ t.val := jt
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
  have no := Peel.impossible (tags u a L) (by simpa using lag) stay
  exact no ⟨terminalX,total⟩

end RecamanPairSearch

namespace RecamanPairSearch
open ShallowFrontier ShallowTag

theorem trimmed_window {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (t d : Fin N)
    (s : Fin (N+1)) (w : finite_walk_witness u s t) (last : ∀ k, finite_walk_witness u k t → k ≤ s)
    (hd : d∈recaman_deep_free_window_descents u t)
    (least : ∀ e∈recaman_deep_free_window_descents u t,d ≤ e) :
    afterFirstFree (tags u s.val (t.val-s.val+1))=view u d t := by
  classical
  have use (e : Fin N) (free : ShallowFrontier.free u e) (se : s.val ≤ e.val) (et : e < t) :
      e∈recaman_deep_free_window_descents u t :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr free,et,fun k hk => (last k hk).trans se⟩
  obtain ⟨freeD,dt,after⟩ := Finset.mem_filter.mp hd
  have uf : free u d := Finset.mem_sdiff.mp freeD
  have sd : s.val ≤ d.val := after s w
  have dt' : d.val < t.val := dt
  let k := d.val-s.val
  let n := t.val+1-d.val
  have sk : s.val+k=d.val := by dsimp [k]; omega
  have kn : k+n=t.val-s.val+1 := by dsimp [k,n]; omega
  have npos : 0 < n := by dsimp [n]; omega
  have noU (c : Char) (hc : c∈tags u s.val k) : (c != 'U')=true := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    have ik := List.mem_range.mp hi
    have lt : s.val+i < d.val := by omega
    let e : Fin N := ⟨s.val+i,by have := d.isLt; omega⟩
    have cne : tag u e.val ≠ 'U' := by
      intro ev
      have he := use e ((tag_free_iff u hu e).mp ev) (by dsimp [e]; omega) (by change s.val+i < t.val; omega)
      have wrong := least e he
      change d.val ≤ s.val+i at wrong
      omega
    simpa only [bne_iff_ne] using cne
  have letter := (tag_free_iff u hu d).mpr uf
  have head : tags u d.val n='U'::tags u (d.val+1) (n-1) := by
    (conv_lhs => rw [show n=1+(n-1) by omega,tags_add,tags_one,letter]) <;> rfl
  rw [←kn,tags_add,sk]
  unfold afterFirstFree
  rw [List.dropWhile_append_of_pos noU]
  change (tags u d.val n).dropWhile (fun c => c != 'U')=tags u d.val n
  rw [head] <;> rfl

theorem latest_vacancies {N : ℕ} (u : Fin (N+1) → ℤ) (t : Fin N) (s : Fin (N+1))
    (w : finite_walk_witness u s t) (latest : ∀ z, finite_walk_witness u z t → z ≤ s) :
    vacancies u s.val (t.val-s.val)=(recaman_deep_free_window_descents u t).card := by
  classical
  rw [show t.val=t.castSucc.val from rfl,recaman_interval_unreserved_descent_count u s t.castSucc w.1.le]
  apply congrArg Finset.card
  ext i
  simp only [recaman_deep_free_window_descents,Finset.mem_filter,Fin.castSucc_lt_castSucc_iff]
  constructor
  · rintro ⟨f,si,it⟩
    exact ⟨f,it,fun k hk => (latest k hk).trans si⟩
  · rintro ⟨f,it,after⟩
    exact ⟨f,after s w,it⟩

theorem payer_near_next {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (d : Fin N) (p : d∈recaman_two_vacancy_payers u) :
    ∃ e : Fin N, d < e ∧ e.val ≤ d.val+2 ∧ free u e := by
  classical
  obtain ⟨t,_,v,dv,vt,_,_,_,_,code,_⟩ := payer_source u hu d p
  have cert : rigidCodes.all (fun x => x[1]?==some 'U' || x[2]?==some 'U')=true := by decide +kernel
  have yes := List.all_eq_true.mp cert _ code
  change ((tags u d.val (t.val+1-d.val))[1]?==some 'U' ||
    (tags u d.val (t.val+1-d.val))[2]?==some 'U') = true at yes
  obtain ⟨k,good,hk⟩ : ∃ k : ℕ, (tags u d.val (t.val+1-d.val))[k]?=some 'U' ∧ (k=1 ∨ k=2) := by
    rcases Bool.or_eq_true_iff.mp yes with h|h
    · exact ⟨1,beq_iff_eq.mp h,Or.inl rfl⟩
    · exact ⟨2,beq_iff_eq.mp h,Or.inr rfl⟩
  have n : k < t.val+1-d.val := by
    by_contra! no
    rw [List.getElem?_eq_none (by simpa using no)] at good
    contradiction
  have ustep : tag u (d.val+k)='U' := by simpa only [tags,List.getElem?_map,List.getElem?_range n,Option.map_some,Option.some.injEq] using good
  let e : Fin N := ⟨d.val+k,by have := t.isLt; have dt : d.val < t.val := dv.trans vt; omega⟩
  exact ⟨e,by change d.val < d.val+k; omega,by change d.val+k ≤ d.val+2; omega,(tag_free_iff u hu e).mp ustep⟩

theorem last_payer_one_step {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (t e : Fin N)
    (hit : t∈finite_walk_witnessed_up_steps u) (he : e∈recaman_deep_free_window_descents u t)
    (last : ∀ i∈recaman_deep_free_window_descents u t,i ≤ e) (p : e∈recaman_two_vacancy_payers u) :
    tag u (t.val-1)='U' := by
  classical
  obtain ⟨v,ev,near,fv⟩ := payer_near_next u hu e p
  obtain ⟨freeE,et,after⟩ := Finset.mem_filter.mp he
  have tv : t < v := by
    rcases lt_trichotomy v t with vt|vt|vt
    · have included := last v (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr fv,vt,fun s sw => (after s sw).trans ev.le⟩)
      exact (ev.not_ge included).elim
    · subst v
      have up := (Finset.mem_filter.mp hit).2.1
      have down := (Finset.mem_filter.mp fv.1).2
      omega
    · exact vt
  have eq : t.val-1=e.val := by have : t.val < v.val := tv; have : e.val < t.val := et; omega
  rw [eq]
  exact (tag_free_iff u hu e).mpr (Finset.mem_sdiff.mp freeE)

theorem initial_payer_code {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (d t : Fin N)
    (dmem : d∈recaman_deep_free_window_descents u t)
    (dmin : ∀ i∈recaman_deep_free_window_descents u t,d ≤ i) (p : d∈recaman_two_vacancy_payers u)
    (size : 3 ≤ (recaman_deep_free_window_descents u t).card) :
    ∃ q∈rigidCodes,q <+: view u d t := by
  classical
  obtain ⟨v,_,_,_,_,_,_,_,_,code,_⟩ := payer_source u hu d p
  refine ⟨_,code,?_⟩
  rcases views_comparable u d v t with pre|op
  · exact pre
  have cap := op.count_le (a := 'U')
  rw [rigid_two _ code] at cap
  have dt : d.val < t.val := (Finset.mem_filter.mp dmem).2.1
  change (tags u d.val (t.val+1-d.val)).count 'U' ≤ 2 at cap
  rw [tagged_vacancies u hu _ _ (by have := t.isLt; omega)] at cap
  have ne : d.castSucc ≤ t.succ := by change d.val ≤ t.val+1; omega
  have c := recaman_interval_unreserved_descent_count u d.castSucc t.succ ne
  change vacancies u d.val (t.val+1-d.val)=_ at c
  rw [c] at cap
  have larger : recaman_deep_free_window_descents u t⊆
      ((finite_walk_down_steps u) \ (recaman_shallow_witness_targets u).image (recaman_shallow_area_assignment u)).filter
        (fun x : Fin N => d.castSucc ≤ x.castSucc ∧ x.castSucc < t.succ) := by
    intro x hx
    obtain ⟨f,xt,_⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨f,Fin.castSucc_le_castSucc_iff.mpr (dmin x hx),
      by change x.val < t.val+1; have : x.val < t.val := xt; omega⟩
  have := Finset.card_le_card larger
  omega

end RecamanPairSearch

theorem recaman_rigid_peeling : recaman_rigid_peeling_property := by
  classical
  intro N u hu t ht size
  let A:=recaman_deep_free_window_descents u t
  have separated (d : Fin N) (hd : d∈A) (e : Fin N) (he : e∈A) (de : d < e)
      (gap : ∀ i∈A,d < i → i < e → False) :
      ¬(d∈recaman_two_vacancy_payers u ∧ e∈recaman_two_vacancy_payers u) := by
    obtain ⟨fe,et,_⟩ := Finset.mem_filter.mp he
    apply RecamanPairSearch.payers_separated u hu d e de (Finset.mem_sdiff.mp fe)
    intro i di ie free
    apply gap i _ di ie
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr free,ie.trans et,
      fun s sw => ((Finset.mem_filter.mp hd).2.2 s sw).trans di.le⟩
  rcases RecamanPairSearch.peel_four_or_three A _ size separated with ok|bad
  · exact ok
  · obtain ⟨three,d,hd,e,he,pd,pe,first,last⟩ := bad
    obtain ⟨hit,deep⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hit).2.2
    let Z := Finset.univ.filter (fun i => finite_walk_witness u i t)
    have ne : Z.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
    let s:=Z.max' ne
    have w : finite_walk_witness u s t := (Finset.mem_filter.mp (Finset.max'_mem _ ne)).2
    have latest (y) (hy : finite_walk_witness u y t) : y ≤ s :=
      Finset.le_max' Z y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)
    have qty := (RecamanPairSearch.latest_vacancies u t s w latest).trans three
    have tail := RecamanPairSearch.last_payer_one_step u hu t e hit he last pe
    have lead := RecamanPairSearch.initial_payer_code u hu d t hd first pd size
    rw [←RecamanPairSearch.trimmed_window u hu t d s w latest hd first] at lead
    exact (RecamanPairSearch.three_ending_after_last_free u hu t hit deep s w latest qty tail lead).elim

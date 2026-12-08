import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanShallowTaggedFactorExclusions
import AFTD.Kb.Tcs.RecamanDeepWindowTwoUnreservedDescents
import AFTD.Kb.Tcs.RecamanLocalShallowChargeDensity
import AFTD.Kb.Tcs.RecamanWitnessLagLocalShallowChargeBound
import AFTD.Kb.Tcs.RecamanWitnessLengthModFour
import AFTD.Kb.Tcs.RecamanShallowChargeFactorExclusions
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.RecamanLevelArea
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanFloorAreaCharge
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.CslibURMStateExt
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.NatSegment

/-!
# recaman_deep_two_vacancy_word_certificate

Topic: combinatorics   Node: bb6dd9944ad1

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§3, 5, 7 and 9.

With at most two unreserved descents in a deep latest window, the suffix from its first unreserved descent belongs to a finite prefix-free code. Only three codewords survive the additional terminal and one-step tests.
-/

namespace ShallowFrontier

theorem sigRev_append (x y : List Bool) :
    sigRev (x++y) = ((sigRev y).1+(sigRev x).1,
      (sigRev y).2 + (x.length:ℤ)*(sigRev y).1 + (sigRev x).2) := by
  induction x with
  | nil => simp [sigRev]
  | cons b x ih =>
    simp only [List.cons_append,sigRev,ih,List.length_cons,Nat.cast_add,Nat.cast_one]
    apply Prod.ext <;> simp only <;> ring

theorem moment_bounds (w : List Bool) :
    let n : ℤ := w.length
    let h := (sigRev w).1
    let a := (sigRev w).2;
    -n ≤ h ∧ h ≤ n ∧ -(n^2-h^2) ≤ 4*a-2*(n-1)*h ∧ 4*a-2*(n-1)*h ≤ n^2-h^2 := by
  induction w with
  | nil => decide
  | cons b w ih =>
    dsimp only at ih
    obtain ⟨lo,hi,mlo,mhi⟩ := ih
    cases b <;> simp only [List.length_cons,Nat.cast_add,Nat.cast_one,sigRev,Bool.false_eq_true,
      if_false,if_true] <;> refine ⟨by omega,by omega,?_,?_⟩ <;> nlinarith

def remainingMoment (n : ℕ) (h a : ℤ) : Bool :=
  let k : ℤ := n
  let d := 1-h
  let v := -1-a-k*h
  decide (-k ≤ d ∧ d ≤ k ∧ -(k^2-d^2) ≤ 4*v-2*(k-1)*d ∧ 4*v-2*(k-1)*d ≤ k^2-d^2)

theorem remainingMoment_true (past future : List Bool) (fin : sigRev (future++past) = (1,-1)) :
    remainingMoment future.length (sigRev past).1 (sigRev past).2 = true := by
  rw [sigRev_append] at fin
  have h := congrArg Prod.fst fin
  have a := congrArg Prod.snd fin
  dsimp only at h a
  have hd : 1-(sigRev past).1=(sigRev future).1 := by omega
  have ad : -1-(sigRev past).2-(future.length:ℤ)*(sigRev past).1=(sigRev future).2 := by linarith
  simp only [remainingMoment,hd,ad,decide_eq_true_eq]
  exact moment_bounds future

end ShallowFrontier

namespace RecamanPairSearch
open ShallowFrontier

def patterns : List (List Char) := [
  ['P','-','-'],
  ['P','+','+','-'],
  ['P','-','+','+','+','+','+','+'],
  ['P','-','+','+','+','+','+','-'],
  ['P','-','+','+','+','+','-','-'],
  ['P','-','+','+','+','-','+','+','+'],
  ['P','-','+','+','+','-','-','+','+','+','+','+'],
  ['P','-','+','+','+','-','-','+','+','+','+','-'],
  ['P','-','+','+','+','-','-','+','+','+','-','-'],
  ['P','+','-','-','-'],
  ['P','-','+','-','-'],
  ['P','+','P'],
  ['P','+','-','+','-','-','-'],
  ['P','+','-','+','+','-','P']]

def codes : List (List Char) := [
  ['U','U','P','P','+','+','+','+'],
  ['U','+','U','P','P','+','+','+','P','+','+'],
  ['U','P','P','+','+','+','+','P','+','U','+'],
  ['U','P','P','+','+','+','+','U','+','P','+'],
  ['U','P','P','+','+','+','P','+','U','+','+'],
  ['U','P','P','+','+','+','U','+','P','+','+'],
  ['U','P','U','+','+','P','+','+','+','P','+'],
  ['U','+','U','P','+','+','+','+','+','P','P','+'],
  ['U','U','P','+','+','+','+','+','+','P','P','+'],
  ['U','+','+','+','+','U','P','P','+','+','+','P','+'],
  ['U','+','P','+','+','+','+','+','U','P','P','+','+'],
  ['U','+','P','P','+','U','+','P','P','+','+','+','+'],
  ['U','+','P','+','U','P','+','+','+','+','+','P','P','+'],
  ['U','P','P','+','U','+','P','P','+','+','+','P','+','+'],
  ['U','+','P','+','+','+','+','U','P','P','+','+','+','P','+'],
  ['U','P','P','+','+','+','P','P','+','+','+','P','+','U','+'],
  ['U','P','P','+','+','+','P','P','+','+','+','U','+','P','+'],
  ['U','P','P','+','+','+','P','P','+','U','+','+','+','P','+'],
  ['U','P','P','+','+','+','P','U','+','P','+','+','+','P','+'],
  ['U','P','P','+','U','+','+','+','P','+','+','+','P','P','+'],
  ['U','P','P','+','U','+','P','+','+','+','+','+','P','P','+'],
  ['U','P','U','+','P','+','+','+','P','+','+','+','P','P','+'],
  ['U','+','P','+','U','P','+','+','+','P','+','+','+','P','P','+'],
  ['U','+','U','P','P','+','+','+','+','P','+','+','+','P','P','+'],
  ['U','P','P','+','+','+','U','+','+','P','+','+','+','P','P','+'],
  ['U','+','+','+','P','P','+','+','+','U','P','P','+','+','+','P','+'],
  ['U','+','+','P','+','+','+','U','P','P','+','+','+','P','P','+','+'],
  ['U','+','P','P','+','+','+','+','P','+','+','+','P','+','U','P','+'],
  ['U','+','P','P','+','+','+','+','P','+','+','+','U','+','P','P','+'],
  ['U','P','+','U','P','+','+','+','+','+','P','P','+','+','+','P','P','+'],
  ['U','+','P','+','+','+','P','P','+','+','+','U','P','P','+','+','+','P','+'],
  ['U','P','P','+','+','+','P','+','U','+','P','P','+','+','+','P','P','+','+'],
  ['U','P','P','+','+','+','P','P','+','U','+','P','+','+','+','+','P','P','+'],
  ['U','P','P','+','+','+','P','P','+','U','+','P','+','+','+','P','P','+','+'],
  ['U','P','P','+','U','+','P','+','+','+','+','P','P','+','+','+','P','P','+'],
  ['U','+','P','P','+','+','+','P','P','+','U','+','+','P','+','+','+','P','P','+'],
  ['U','+','P','P','+','U','+','+','P','+','+','+','P','P','+','+','+','P','P','+'],
  ['U','P','+','U','P','+','+','+','P','+','+','+','P','P','+','+','+','P','P','+'],
  ['U','+','P','+','+','+','+','P','P','+','U','+','P','P','+','+','+','P','P','+','+'],
  ['U','+','P','+','+','+','P','P','+','+','+','P','P','+','U','+','P','P','+','+','+','P','P','+','+']]

def afterFirstFree (w : List Char) : List Char := w.dropWhile (fun c => c != 'U')

def agrees (p c : Char) : Bool := if p='-' then c=='P' || c=='U' else p==c

def prefixPattern : List Char → List Char → Bool
  | [],_ => true
  | _::_,[] => false
  | p::ps,c::cs => agrees p c && prefixPattern ps cs

def permitted (rev : List Char) := !(patterns.any (fun p => prefixPattern p.reverse rev))

structure State where
  rev : List Char
  height : ℤ
  area : ℤ
  peak : ℤ
  draw : ℤ
  unused : ℕ

def root : State := ⟨[],0,0,0,0,0⟩
def step (s : State) (c : Char) : State :=
  let h := s.height + if c=='+' then 1 else -1
  ⟨c::s.rev,h,s.area+s.height,max s.peak h,max s.draw (s.peak-h),s.unused+(if c='U' then 1 else 0)⟩

def live (s : State) := decide (s.unused≤ 2) && !(s.height==0 && s.area==0) && permitted s.rev

def feasible (n : ℕ) (s : State) : Bool :=
  remainingMoment n s.height s.area &&
    decide (2*(n:ℤ) ≤ 19+26*(2-(s.unused:ℤ))+5*(1-s.height))

def terminal (s : State) := s.height==1 && s.area== -1 && decide (3≤ s.draw) && permitted ('+'::s.rev)

def rigidCodes : List (List Char) := [
  ['U','U','P','P','+','+','+','+'],
  ['U','+','U','P','P','+','+','+','+','P','+','+','+','P','P','+'],
  ['U','U','P','+','+','+','+','+','+','P','P','+']]

def deathPatterns : List (List Char) := [
  ['P','+','+','-'],
  ['P','+','-','+','+','+','-'],
  ['P','+','-','-','+','-','-'],
  ['P','-','+','-','+','-','-'],
  ['P','-','+','+','+','-','-','-'],
  ['P','+','-','+','-','+','+','+','+'],
  ['P','+','-','+','-','+','+','+','-'],
  ['P','-','+','+','+','-','+','+','+'],
  ['P','-','+','+','+','-','+','+','-'],
  ['P','-','+','+','+','-','+','-','+','+','+'],
  ['P','-','+','+','+','-','+','-','+','+','-'],
  ['P','-','+','+','-','+','+','+','-','+','+'],
  ['P','-','+','+','-','+','+','+','-','+','-'],
  ['P','-','+','-','+','+','+','+','-','-','-'],
  ['P','+','-','-','+','+','+','-','+','+','+','-'],
  ['P','-','+','-','+','+','-','+','+','+','-','-','-'],
  ['P','-','+','+','+','-','-','+','-','+','+','+','-','+','+'],
  ['P','-','+','+','+','-','-','+','-','+','+','+','-','+','-']]

def hasDeath (w : List Char) : Bool :=
  w.tails.any (fun x => deathPatterns.any (fun p => prefixPattern p x))

def pending (w : List Char) : Bool :=
  w.tails.any (fun x => (x[0]? == some 'P') && ShallowFrontier.noFirstHit (x.map (fun c => c=='+')))

def rigidOrBlocked (w : List Char) : Bool :=
  rigidCodes.contains (afterFirstFree w) || hasDeath w ||
    (pending w && ['+','P','U'].all (fun c => hasDeath (w++[c])))

def decoded (s : State) : Bool :=
  s.unused==2 && (codes.contains (afterFirstFree ('+'::s.rev).reverse) && rigidOrBlocked ('+'::s.rev).reverse)

def alphabet : List Char := ['+','P','U']

def check : ℕ → State → Bool
  | 0,s => !terminal s || decoded s
  | n+1,s => !feasible (n+1) s || alphabet.all (fun c =>
      let q := step s c
      !live q || check n q)

def allowedLags : List ℕ := [3,7,11,15,19,23,27,31,35]

theorem sound_code : ∀ x∈codes, ∀ y∈codes, x <+: y → x=y := by
  have ok : codes.all (fun x => codes.all (fun y => decide (x <+: y → x=y)))=true := by
    set_option maxRecDepth 8192 in decide +kernel
  exact fun x hx y hy => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok x hx) y hy)

theorem start3 : check 3 root=true := by
  set_option maxRecDepth 32768 in
    set_option maxHeartbeats 0 in decide +kernel

theorem start7 : check 7 root=true := by
  set_option maxRecDepth 32768 in
    set_option maxHeartbeats 0 in decide +kernel

theorem start11 : check 11 root=true := by
  set_option maxRecDepth 32768 in
    set_option maxHeartbeats 0 in decide +kernel

theorem start15 : check 15 root=true := by
  set_option maxRecDepth 32768 in
    set_option maxHeartbeats 0 in decide +kernel

theorem start19 : check 19 root=true := by
  set_option maxRecDepth 32768 in
    set_option maxHeartbeats 0 in decide +kernel

theorem start23 : check 23 root=true := by
  set_option maxRecDepth 32768 in
    set_option maxHeartbeats 0 in decide +kernel

theorem start27 : check 27 root=true := by
  set_option maxRecDepth 32768 in
    set_option maxHeartbeats 0 in decide +kernel

theorem start31 : check 31 root=true := by
  set_option maxRecDepth 32768 in
    set_option maxHeartbeats 0 in decide +kernel

theorem start35 : check 35 root=true := by
  set_option maxRecDepth 32768 in
    set_option maxHeartbeats 0 in decide +kernel


theorem starts (n : ℕ) (hn : n∈allowedLags) : check n root=true := by
  simp only [allowedLags,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start3
  · exact start7
  · exact start11
  · exact start15
  · exact start19
  · exact start23
  · exact start27
  · exact start31
  · exact start35

def scan (s : State) : List Char → State
  | [] => s
  | c::cs => scan (step s c) cs

def admissible (s : State) : List Char → Prop
  | [] => True
  | c::cs => feasible (cs.length+1) s=true ∧ c∈alphabet ∧ live (step s c)=true ∧ admissible (step s c) cs

theorem walk_check (w : List Char) (s : State) (good : admissible s w) (checked : check w.length s=true)
    (ended : terminal (scan s w)=true) : decoded (scan s w)=true := by
  induction w generalizing s with
  | nil =>
    change terminal s=true at ended
    simpa [check,scan,ended] using checked
  | cons c cs ih =>
    obtain ⟨rem,letter,alive,rest⟩ := good
    simp only [List.length_cons,check,rem,Bool.not_true,Bool.false_or] at checked
    have child := List.all_eq_true.mp checked c letter
    simp only [alive,Bool.not_true,Bool.false_or] at child
    exact ih _ rest child ended

theorem certificate (w : List Char) (lag : w.length∈allowedLags) (good : admissible root w)
    (ended : terminal (scan root w)=true) :
    (scan root w).unused=2 ∧ (afterFirstFree ('+'::(scan root w).rev).reverse∈codes ∧
      rigidOrBlocked ('+'::(scan root w).rev).reverse=true) := by
  have h := walk_check w root good (starts _ lag) ended
  simpa only [decoded,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] using h

end RecamanPairSearch

namespace RecamanPairSearch
open ShallowFrontier ShallowTag

theorem recognized_patterns : ∀ p∈patterns, ∃ i : Fin rules.size, (atRule i.val).word.toList=p := by
  have yes : patterns.all (fun p => (List.range rules.size).any (fun i => (atRule i).word.toList==p))=true := by
    set_option maxRecDepth 8192 in decide +kernel
  intro p hp
  obtain ⟨i,mem,matchP⟩ := List.any_eq_true.mp (List.all_eq_true.mp yes p hp)
  exact ⟨⟨i,List.mem_range.mp mem⟩,beq_iff_eq.mp matchP⟩

theorem complete_prefix {p w : List Char} (h : prefixPattern p w=true) :
    ∃ x tail : List Char, w=x++tail ∧ matchesPattern p x=true := by
  induction p generalizing w with
  | nil => exact ⟨[],w,rfl,rfl⟩
  | cons a p ih =>
    cases w with
    | nil => simp [prefixPattern] at h
    | cons b w =>
      obtain ⟨letter,more⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨x,tail,eq,hm⟩ := ih more
      refine ⟨b::x,tail,by simp [eq],Bool.and_eq_true_iff.mpr ⟨letter,hm⟩⟩

theorem match_append {p q x y : List Char} (h : matchesPattern p x=true) (g : matchesPattern q y=true) :
    matchesPattern (p++q) (x++y)=true := by
  induction p generalizing x with
  | nil => cases x with
    | nil => exact g
    | cons b x => simp [matchesPattern] at h
  | cons a p ih =>
    cases x with
    | nil => simp [matchesPattern] at h
    | cons b x =>
      obtain ⟨hb,rest⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨hb,ih rest⟩

theorem match_reverse {p w : List Char} (h : matchesPattern p w=true) : matchesPattern p.reverse w.reverse=true := by
  induction p generalizing w with
  | nil => cases w <;> simp_all [matchesPattern]
  | cons a p ih =>
    cases w with
    | nil => simp [matchesPattern] at h
    | cons b w =>
      obtain ⟨hb,rest⟩ := Bool.and_eq_true_iff.mp h
      rw [List.reverse_cons,List.reverse_cons]
      exact match_append (ih rest) (Bool.and_eq_true_iff.mpr ⟨hb,rfl⟩)

theorem permitted_tags {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (a n : ℕ) (bd : a+n≤ N) :
    permitted (tags u a n).reverse=true := by
  have safe := safe_tags u hu a n bd
  unfold permitted
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨p,mem,bad⟩ := List.any_eq_true.mp bad
  obtain ⟨i,eqi⟩ := recognized_patterns _ mem
  obtain ⟨x,tail,eqw,hm⟩ := complete_prefix bad
  have sub : x.reverse <:+ tags u a n := ⟨tail.reverse,by simpa using congrArg List.reverse eqw.symm⟩
  have deny := safe i x.reverse sub.isInfix
  rw [eqi] at deny
  have ok := match_reverse hm
  simp only [List.reverse_reverse] at ok
  exact Bool.noConfusion (ok.symm.trans deny)

theorem tag_free_iff {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (d : Fin N) :
    tag u d.val='U' ↔ free u d := by
  classical
  have key : (∃ e : Fin N, e.val=d.val ∧ paid u e) ↔ paid u d := by
    constructor
    · rintro ⟨e,eq,p⟩
      simpa only [Fin.ext eq] using p
    · exact fun p => ⟨d,rfl,p⟩
  have down : d∈finite_walk_down_steps u ↔ signAt u d.val=false := by
    constructor
    · intro e
      have D := (Finset.mem_filter.mp e).2
      simp [signAt,ShallowFrontier.H,point_cast,point_succ,D] <;> omega
    · exact down_from_letter u hu d
  change tag u d.val='U' ↔ d∈finite_walk_down_steps u ∧ ¬paid u d
  rw [down]
  cases sg : signAt u d.val <;> by_cases p : paid u d <;> simp [tag,sg,key,p]

theorem tags_one {N : ℕ} (u : Fin (N+1) → ℤ) (a : ℕ) : tags u a 1=[tag u a] := by simp [tags]

theorem scan_append (s : RecamanPairSearch.State) (w x : List Char) :
    scan s (w++x)=scan (scan s w) x := by
  induction w generalizing s with
  | nil => rfl
  | cons c w ih => exact ih (step s c)

noncomputable def actual {N : ℕ} (u : Fin (N+1) → ℤ) (a n : ℕ) := scan root (tags u a n)

theorem actual_succ {N : ℕ} (u : Fin (N+1) → ℤ) (a n : ℕ) :
    actual u a (n+1)=step (actual u a n) (tag u (a+n)) := by
  simp only [actual,tags_add,tags_one,scan_append,scan]

theorem actual_data {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (a n : ℕ) (bd : a+n≤ N) :
    let s := actual u a n
    let v := ShallowFrontier.track u a 0 n
    s.rev=(tags u a n).reverse ∧ s.height=v.height ∧ s.area=v.area ∧ s.peak=v.peak ∧ s.draw=v.draw ∧
      s.unused=vacancies u a n := by
  classical
  induction n with
  | zero => simp [actual,tags,scan,root,ShallowFrontier.track,ShallowFrontier.root,vacancies]
  | succ n ih =>
    obtain ⟨ww,hh,aa,pp,dd,cc⟩ := ih (by omega)
    let d : Fin N := ⟨a+n,by omega⟩
    have same : freeAt u (a+n) ↔ free u d := by
      constructor
      · rintro ⟨e,eq,hd⟩
        simpa only [show e=d from Fin.ext eq] using hd
      · exact fun hd => ⟨d,rfl,hd⟩
    have unit : vacancies u (a+n) 1 = if tag u (a+n)='U' then 1 else 0 := by
      simp only [vacancies,Finset.sum_range_one,Nat.add_zero,same,←tag_free_iff u hu d] <;> rfl
    simp only [actual_succ,step,ShallowFrontier.track,ShallowFrontier.move,ww,hh,aa,pp,dd,cc,tag_bits,
      tags_add,tags_one,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
      vacancies_add,unit,and_self]

theorem latest_no_duplicate {N : ℕ} (u : Fin (N+1) → ℤ) (s : Fin (N+1)) (t : Fin N)
    (w : finite_walk_witness u s t) (latest : ∀ z, finite_walk_witness u z t → z≤ s)
    (z : Fin (N+1)) (sz : s< z) (zt : z≤ t.castSucc) :
    ¬ (u z=u s ∧ recaman_level_area u (u s) z=recaman_level_area u (u s) s) := by
  rintro ⟨h,a⟩
  have lt : z< t.castSucc := by
    rcases lt_or_eq_of_le zt with e|e
    · exact e
    · rw [e] at h; have := w.2.1; omega
  have L := recaman_level_area_difference u (u s) lt.le
  have R := recaman_level_area_difference u (u s) w.1.le
  rw [w.2.2] at R
  have wit : finite_walk_witness u z t := by
    refine ⟨lt,by rw [h]; exact w.2.1,?_⟩
    rw [h]; omega
  exact sz.not_ge (latest z wit)

end RecamanPairSearch

namespace RecamanPairSearch
open ShallowFrontier ShallowTag

theorem deep_primitive_word {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (t : Fin N) (hit : t∈finite_walk_witnessed_up_steps u) (deep : t∉recaman_shallow_witness_targets u)
    (s : Fin (N+1)) (w : finite_walk_witness u s t) (latest : ∀ z, finite_walk_witness u z t → z≤ s)
    (two : vacancies u s.val (t.val-s.val)≤ 2) :
    afterFirstFree (tags u s.val (t.val-s.val+1))∈codes ∧
      rigidOrBlocked (tags u s.val (t.val-s.val+1))=true := by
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
  have room (k r : ℕ) (sum : k+r=L) : (X k).unused+vacancies u (a+k) r≤ 2 := by
    have c := (actual_data u hu a k (by omega)).2.2.2.2.2
    change (X k).unused = _ at c
    rw [c,←vacancies_add,sum]
    exact two
  have fits (k r : ℕ) (sum : k+r=L) : feasible r (X k)=true := by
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
  have stillLive (k : ℕ) (pos : 0< k) (kl : k≤ L) : live (X k)=true := by
    obtain ⟨rev,_,_,_,_,cnt⟩ := actual_data u hu a k (by omega)
    change (X k).rev=_ at rev
    have bound := room k (L-k) (by omega)
    have count : (X k).unused≤ 2 := by omega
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
    have allowed := permitted_tags u hu a k (by omega)
    simp [live,count,rev,allowed] <;> tauto
  have follow (k r : ℕ) (sum : k+r=L) : admissible (X k) (tags u (a+k) r) := by
    induction r generalizing k with
    | zero => simp [tags,admissible]
    | succ r ih =>
      rw [show r+1=1+r by omega,tags_add,tags_one,List.singleton_append]
      have pos : a+k+1=a+(k+1) := by omega
      rw [pos]
      change feasible ((tags u (a+(k+1)) r).length+1) (X k)=true ∧ tag u (a+k)∈alphabet ∧
        live (step (X k) (tag u (a+k)))=true ∧ admissible (step (X k) (tag u (a+k))) (tags u (a+(k+1)) r)
      have stepX : step (X k) (tag u (a+k))=X (k+1) := (actual_succ u a k).symm
      rw [tags_len,stepX]
      refine ⟨fits k (r+1) sum,?_,stillLive (k+1) (by omega) (by omega),ih (k+1) (by omega)⟩
      have mem := tags_alpha u (a+k) 1 (tag u (a+k)) (by simp [tags_one])
      simp only [ShallowTag.alphabet,RecamanPairSearch.alphabet,List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
      tauto
  have hlen := recaman_witness_lag_bound_unreserved_descents u hu s t w
  have mod := recaman_witness_length_mod_four N u hu s t w
  change L≤ 12+13*vacancies u a L at hlen
  change L%4=3 at mod
  change vacancies u a L≤ 2 at two
  have lag : L∈allowedLags := by simp only [allowedLags,List.mem_cons,List.not_mem_nil,or_false]; omega
  have stay := follow 0 L (by omega)
  have hroot : X 0=root := by simp [X,actual,tags,scan]
  rw [hroot,Nat.add_zero] at stay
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
  have decided := certificate (tags u a L) (by simpa using lag) stay terminalX
  have code := decided.2
  change afterFirstFree ('+'::(X L).rev).reverse∈codes ∧ rigidOrBlocked ('+'::(X L).rev).reverse=true at code
  rw [rev,List.reverse_cons,List.reverse_reverse] at code
  change afterFirstFree (tags u a (L+1))∈codes ∧ rigidOrBlocked (tags u a (L+1))=true
  rwa [full]

theorem deep_primitive_decoded {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (t : Fin N) (hit : t∈finite_walk_witnessed_up_steps u) (deep : t∉recaman_shallow_witness_targets u)
    (s : Fin (N+1)) (w : finite_walk_witness u s t) (latest : ∀ z, finite_walk_witness u z t → z≤ s)
    (two : vacancies u s.val (t.val-s.val)≤ 2) :
    afterFirstFree (tags u s.val (t.val-s.val+1))∈codes :=
  (deep_primitive_word u hu t hit deep s w latest two).1

end RecamanPairSearch

theorem recaman_deep_two_vacancy_word_certificate {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (t : Fin N) (hit : t∈finite_walk_witnessed_up_steps u) (deep : t∉recaman_shallow_witness_targets u)
    (s : Fin (N+1)) (w : finite_walk_witness u s t) (latest : ∀ z, finite_walk_witness u z t → z≤ s)
    (two : ShallowFrontier.vacancies u s.val (t.val-s.val)≤ 2) :
    RecamanPairSearch.afterFirstFree (ShallowTag.tags u s.val (t.val-s.val+1))∈RecamanPairSearch.codes ∧
      RecamanPairSearch.rigidOrBlocked (ShallowTag.tags u s.val (t.val-s.val+1))=true := RecamanPairSearch.deep_primitive_word u hu t hit deep s w latest two

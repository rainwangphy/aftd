import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanShallowSourceDeadAtCut
import AFTD.Kb.Tcs.RecamanPendingShallowSourcesSeparated
import AFTD.Kb.Tcs.RecamanShallowChargeIsLatestWitness
import AFTD.Kb.Tcs.RecamanLevelArea
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.Tcs.RecamanFloorAreaCharge
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# recaman_shallow_charge_factor_exclusions

Topic: combinatorics   Node: e28e965d8881

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §§5, 7 and 9.

Within a segment allowing at most one exceptional unreserved descent, each of eleven obstruction factors can start only at the exception, and a minus-plus-minus obstruction must contain the exception at one of its two descents.
-/

namespace ShallowFrontier

def singleRules : List (List Bool) := [[false,false,false],[false,true,true,false],[false,false,true,true,true,true,true,true],[false,false,true,true,true,true,true,false],[false,false,true,true,true,true,false,false],[false,false,true,true,true,false,true,true,true],[false,false,true,true,true,false,false,true,true,true,true,true],[false,false,true,true,true,false,false,true,true,true,true,false],[false,false,true,true,true,false,false,true,true,true,false,false],[false,true,false,false,false],[false,false,true,false,false]]

def pairRule : List Bool := [false,true,false]

def timed (rev : List Bool) (marked : Option ℕ) (pat : List Bool) (pair : Bool) : Bool :=
  !pat.reverse.isPrefixOf rev ||
    marked == some (rev.length-pat.length) ||
    (pair && marked == some (rev.length-pat.length+2))

def clear (rev : List Bool) (marked : Option ℕ) : Bool :=
  singleRules.all (fun pat => timed rev marked pat false) && timed rev marked pairRule true


def sigRev : List Bool → ℤ × ℤ
  | [] => (0,0)
  | b :: x =>
    let p := sigRev x
    (p.1 + (if b then 1 else -1), p.2+p.1)


def noFirstHit (w : List Bool) : Bool :=
  (List.range w.length).all (fun i => !(w[i]? == some true && sigRev (w.take i).reverse == (1,-1)))


end ShallowFrontier

namespace ShallowFrontier

def point (N n : ℕ) : Fin (N+1) := ⟨min n N, by omega⟩
def H {N : ℕ} (u : Fin (N+1) → ℤ) (n : ℕ) : ℤ := u (point N n)
def F {N : ℕ} (u : Fin (N+1) → ℤ) (r : ℤ) (n : ℕ) : ℤ :=
  recaman_level_area u r (point N n)

theorem point_val {N n : ℕ} (h : n ≤ N) : (point N n).val = n := Nat.min_eq_left h
theorem point_index {N : ℕ} (i : Fin (N+1)) : point N i.val = i :=
  Fin.ext (Nat.min_eq_left (by omega))
theorem point_cast {N : ℕ} (d : Fin N) : point N d.val = d.castSucc := point_index d.castSucc
theorem point_succ {N : ℕ} (d : Fin N) : point N (d.val+1) = d.succ := point_index d.succ

def signAt {N : ℕ} (u : Fin (N+1) → ℤ) (k : ℕ) : Bool := decide (H u (k+1)=H u k+1)
def segment {N : ℕ} (u : Fin (N+1) → ℤ) (a n : ℕ) : List Bool :=
  (List.range n).map (fun i => signAt u (a+i))

@[simp] theorem seg_len {N : ℕ} (u : Fin (N+1) → ℤ) (a n : ℕ) : (segment u a n).length = n := by simp [segment]

theorem seg_add {N : ℕ} (u : Fin (N+1) → ℤ) (a n m : ℕ) :
    segment u a (n+m) = segment u a n ++ segment u (a+n) m := by
  simp [segment,List.range_add,List.map_map,Function.comp_def,Nat.add_assoc]

theorem seg_succ {N : ℕ} (u : Fin (N+1) → ℤ) (a n : ℕ) :
    segment u a (n+1) = segment u a n ++ [signAt u (a+n)] := by
  rw [seg_add]
  simp [segment]

theorem seg_suff {N : ℕ} (u : Fin (N+1) → ℤ) (a n : ℕ) (p : List Bool)
    (hp : p <:+ segment u a n) : p.length ≤ n ∧ segment u (a+(n-p.length)) p.length = p := by
  obtain ⟨l,e⟩ := hp
  have len := congrArg List.length e
  simp only [List.length_append,seg_len] at len
  have pe : n-p.length = l.length := by omega
  rw [pe]
  have eq : l ++ p = segment u a l.length ++ segment u (a+l.length) p.length := by
    rw [e, ←seg_add,len]
  have v := congrArg (List.drop l.length) eq
  exact ⟨by omega,by simpa using v.symm⟩


theorem observe {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (a n : ℕ) (bound : a+n ≤ N) :
    sigRev (segment u a n).reverse = (H u (a+n)-H u a, F u (H u a) (a+n)-F u (H u a) a) := by
  induction n with
  | zero => simp [segment,sigRev]
  | succ n ih =>
    have hl : a+n < N := by omega
    let d : Fin N := ⟨a+n,hl⟩
    have pd : point N (a+n) = d.castSucc := point_cast d
    have ps : point N (a+n+1) = d.succ := point_succ d
    have walk := hu d
    have step := recaman_level_area_step u (H u a) d
    rw [←pd,←ps] at walk step
    change H u (a+n+1)=H u (a+n)+1 ∨ H u (a+n+1)=H u (a+n)-1 at walk
    change F u (H u a) (a+n+1) = F u (H u a) (a+n)+(H u (a+n)-H u a) at step
    rw [seg_succ,List.reverse_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,sigRev,ih (by omega)]
    change (H u (a+n)-H u a + (if signAt u (a+n) then 1 else -1),
      F u (H u a) (a+n)-F u (H u a) a + (H u (a+n)-H u a)) =
      (H u (a+n+1)-H u a,F u (H u a) (a+n+1)-F u (H u a) a)
    unfold signAt
    rcases walk with up | down
    · simp [up,step] <;> omega
    · have nu : H u (a+n+1) ≠ H u (a+n)+1 := by omega
      simp [nu,down,step] <;> omega

theorem take_seg {N : ℕ} (u : Fin (N+1) → ℤ) (a n k : ℕ) (le : k ≤ n) :
    (segment u a n).take k = segment u a k := by
  have e : n=k+(n-k) := by omega
  conv_lhs => rw [e,seg_add]
  simpa using List.take_left (l₁ := segment u a k) (l₂ := segment u (a+k) (n-k))

theorem letter_seg {N : ℕ} (u : Fin (N+1) → ℤ) (a n k : ℕ) (lt : k < n) :
    (segment u a n)[k]? = some (signAt u (a+k)) := by
  simp [segment,List.getElem?_eq_getElem (by simpa using lt : k < (segment u a n).length),
    List.getElem?_eq_getElem (by simpa using lt : k < (List.range n).length),lt]


def singleCertificate (w : List Bool) : Bool :=
  let z := sigRev w.reverse
  w[0]? == some false && noFirstHit w &&
    (z == (0,0) || (2 ≤ z.1 && 0 ≤ z.2) || z.1 ≤ -3)

theorem singleCertificates : singleRules.all singleCertificate = true := by decide +kernel

theorem no_first_hit {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (a n : ℕ) (bound : a+n ≤ N) (start : a < N) (test : noFirstHit (segment u a n) = true)
    (t : Fin N) (before : t.val < a+n) (up : t ∈ finite_walk_witnessed_up_steps u) :
    ¬ finite_walk_witness u (point N a) t := by
  classical
  intro w
  have atime : a < t.val := by simpa only [Fin.lt_def,point_val start.le,Fin.val_castSucc] using w.1
  let k := t.val-a
  have lt : k< n := by dsimp [k]; omega
  have ak : a+k=t.val := by dsimp [k]; omega
  have v := List.all_eq_true.mp test k (List.mem_range.mpr (by simpa using lt))
  have pos := (Finset.mem_filter.mp up).2.1
  have sig : signAt u t.val = true := by simpa [signAt,H,point_cast,point_succ] using pos
  have area := recaman_level_area_difference u (H u a) w.1.le
  unfold H at area
  rw [w.2.2] at area
  have oh := observe u hu a k (by omega)
  rw [ak] at oh
  have he := w.2.1
  have obs : sigRev (segment u a k).reverse = (1,-1) := by
    rw [oh]
    dsimp [F,H]
    rw [point_cast]
    apply Prod.ext <;> dsimp <;> omega
  simp only [letter_seg u a n k lt,ak,sig,take_seg u a n k lt.le,obs] at v
  contradiction

theorem single_loss {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (d : Fin N) (n : ℕ) (pos : 0< n) (bound : d.val+n ≤ N)
    (test : singleCertificate (segment u d.val n) = true) :
    d ∉ (recaman_shallow_witness_targets u).image (recaman_shallow_area_assignment u) := by
  classical
  let c := point N (d.val+n)
  have dc : d.castSucc < c := by
    change d.val < (point N (d.val+n)).val
    rw [point_val bound]; omega
  have facts := test
  simp only [singleCertificate,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at facts
  obtain ⟨⟨_,noHit⟩,bar⟩ := facts
  have nh (t : Fin N) (lt : t.castSucc < c) (up : t ∈ finite_walk_witnessed_up_steps u) :
      ¬ finite_walk_witness u d.castSucc t := by
    have lt' : t.val < d.val+n := by simpa only [c,Fin.lt_def,Fin.val_castSucc,point_val bound] using lt
    simpa only [point_cast] using no_first_hit u hu d.val n bound d.isLt noHit t lt' up
  have profile := observe u hu d.val n bound
  change sigRev (segment u d.val n).reverse =
    (u c-u (point N d.val), recaman_level_area u (u (point N d.val)) c-
      recaman_level_area u (u (point N d.val)) (point N d.val)) at profile
  rw [point_cast] at profile
  rw [profile] at bar
  rcases bar with (zero | high) | fall
  · apply recaman_shallow_source_dead_at_cut u hu d c dc nh
    have lev := congrArg Prod.fst zero
    have area := congrArg Prod.snd zero
    exact Or.inr (Or.inl ⟨by dsimp at lev; omega,by dsimp at area; omega⟩)
  · apply recaman_shallow_source_dead_at_cut u hu d c dc nh
    dsimp at high
    exact Or.inr (Or.inr ⟨by omega,by omega⟩)
  · intro mem
    obtain ⟨t,ht,e⟩ := Finset.mem_image.mp mem
    have g := recaman_shallow_charge_is_latest_witness u hu t ht
    dsimp only at g
    rw [e] at g
    have ct : c ≤ t.castSucc := le_of_not_gt (fun lt => nh t lt (Finset.mem_filter.mp ht).1 g.1)
    have := g.2.2 d.castSucc c le_rfl dc.le ct
    dsimp at fall
    omega


theorem pair_loss {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (d e : Fin N) (de : e.val=d.val+2) (bound : d.val+3 ≤ N)
    (word : segment u d.val 3 = pairRule) :
    d ∉ (recaman_shallow_witness_targets u).image (recaman_shallow_area_assignment u) ∨
    e ∉ (recaman_shallow_witness_targets u).image (recaman_shallow_area_assignment u) := by
  classical
  have str : segment u d.val 2 = [false,true] := by
    rw [←take_seg u d.val 3 2 (by decide),word]
    decide
  have pr := observe u hu d.val 2 (by omega)
  rw [str,←de] at pr
  have small : sigRev [false,true].reverse = (0,-1) := by decide
  rw [small] at pr
  change ((0,-1) : ℤ × ℤ) =
    (u (point N e.val)-u (point N d.val),
     recaman_level_area u (u (point N d.val)) (point N e.val) -
     recaman_level_area u (u (point N d.val)) (point N d.val)) at pr
  simp only [point_cast] at pr
  have hp := congrArg Prod.fst pr
  have ap := congrArg Prod.snd pr
  dsimp only at hp ap
  have same : u e.castSucc = u d.castSucc := by omega
  have nun : noFirstHit (segment u d.val 2) = true := by rw [str]; decide
  have ded : d < e := by change d.val < e.val; omega
  by_contra! both
  obtain ⟨a,ha,ad⟩ := Finset.mem_image.mp both.1
  obtain ⟨b,hb,be⟩ := Finset.mem_image.mp both.2
  have ga := recaman_shallow_charge_is_latest_witness u hu a ha
  have gb := recaman_shallow_charge_is_latest_witness u hu b hb
  dsimp only at ga gb
  rw [ad] at ga
  rw [be] at gb
  have ep : e.castSucc ≤ a.castSucc := by
    by_contra! lt
    have l : a.val < d.val+2 := by simpa only [Fin.lt_def,Fin.val_castSucc,de] using lt
    have g := no_first_hit u hu d.val 2 (by omega) d.isLt nun a l (Finset.mem_filter.mp ha).1
    exact g (by simpa only [point_cast] using ga.1)
  rcases lt_trichotomy a b with ab | eq | ba
  · have h := recaman_pending_shallow_sources_separated u hu a b ha hb ab
      (by rw [ad,be,same]) (by simpa only [be] using ep)
    dsimp only at h
    rw [ad,be] at h
    omega
  · have eq' : d=e := ad.symm.trans ((congrArg (recaman_shallow_area_assignment u) eq).trans be)
    exact ded.ne eq'
  · have h := recaman_pending_shallow_sources_separated u hu b a hb ha ba
      (by rw [ad,be,same]) (by rw [ad]; exact (Fin.castSucc_lt_castSucc_iff.mpr ded).le.trans gb.1.1.le)
    dsimp only at h
    rw [ad,be,same] at h
    omega

def free {N : ℕ} (u : Fin (N+1) → ℤ) (d : Fin N) : Prop :=
  d ∈ finite_walk_down_steps u ∧
    d ∉ (recaman_shallow_witness_targets u).image (recaman_shallow_area_assignment u)

theorem down_from_letter {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (d : Fin N) (letter : signAt u d.val = false) : d ∈ finite_walk_down_steps u := by
  have nd : ¬ (u d.succ = u d.castSucc + 1) := by simpa [signAt,H,point_cast,point_succ] using letter
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hu d).resolve_left nd⟩

theorem clear_under_one_exception {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (a n m : ℕ) (bound : a+n ≤ N) (one : ∀ d : Fin N, a ≤ d.val → d.val < a+n →
      free u d → d.val = a+m) :
    clear (segment u a n).reverse (if m< n then some m else none) = true := by
  classical
  have piece (p : List Bool) (seen : p.reverse.isPrefixOf (segment u a n).reverse = true) :
      p.length ≤ n ∧ segment u (a+(n-p.length)) p.length = p := by
    apply seg_suff
    simpa using seen
  have force (p : List Bool) (p0 : p[0]? = some false) (ps : p.length ≤ n)
      (atP : segment u (a+(n-p.length)) p.length = p) (index : ℕ) (lt : index< p.length)
      (down : p[index]? = some false) :
      let d : Fin N := ⟨a+(n-p.length)+index,by omega⟩
      d ∉ (recaman_shallow_witness_targets u).image (recaman_shallow_area_assignment u) →
      m=n-p.length+index := by
    dsimp only
    let d : Fin N := ⟨a+(n-p.length)+index,by omega⟩
    intro dead
    have l := letter_seg u (a+(n-p.length)) p.length index lt
    rw [atP,down] at l
    have sgn : signAt u d.val=false := (Option.some.inj l).symm
    have e := one d (by dsimp [d]; omega) (by dsimp [d]; omega) ⟨down_from_letter u hu d sgn,dead⟩
    dsimp [d] at e
    omega
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro p hp
    unfold timed
    by_cases seen : p.reverse.isPrefixOf (segment u a n).reverse = true
    · obtain ⟨ps,atP⟩ := piece p seen
      have test := List.all_eq_true.mp singleCertificates p hp
      have p0 : p[0]?=some false := by
        have v := test
        simp only [singleCertificate,Bool.and_eq_true,beq_iff_eq] at v
        exact v.1.1
      have pos : 0< p.length := by
        cases p with
        | nil => simp at p0
        | cons b x => simp
      let d : Fin N := ⟨a+(n-p.length),by omega⟩
      have td : singleCertificate (segment u d.val p.length) = true := by simpa only [d,atP] using test
      have loss := single_loss u hu d p.length pos (by dsimp [d]; omega) td
      have em : m = n-p.length := by simpa only [Nat.add_zero] using force p p0 ps atP 0 pos p0 loss
      simp [seen, em,seg_len,show n-p.length< n by omega]
    · simp [Bool.eq_false_iff.mpr seen]
  · unfold timed
    by_cases seen : pairRule.reverse.isPrefixOf (segment u a n).reverse = true
    · obtain ⟨ps,atP⟩ := piece pairRule seen
      have pl : pairRule.length = 3 := rfl
      have p0 : pairRule[0]?=some false := rfl
      have p2 : pairRule[2]?=some false := rfl
      let d : Fin N := ⟨a+(n-3),by omega⟩
      let e : Fin N := ⟨a+(n-3)+2,by omega⟩
      have po : segment u d.val 3 = pairRule := atP
      rcases pair_loss u hu d e rfl (by dsimp [d]; omega) po with hd | he
      · have em : m = n-3 := by simpa only [pl,Nat.add_zero] using force pairRule p0 ps atP 0 (by decide) p0 hd
        simp [seen,em,pl,seg_len,show n-3< n by omega]
      · have em : m = n-3+2 := force pairRule p0 ps atP 2 (by decide) p2 he
        simp [seen,em,pl,seg_len,show n-3+2< n by omega]
    · simp [Bool.eq_false_iff.mpr seen]

end ShallowFrontier

theorem recaman_shallow_charge_factor_exclusions {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (a n m : ℕ) (bound : a+n ≤ N) (one : ∀ d : Fin N, a ≤ d.val → d.val < a+n →
      ShallowFrontier.free u d → d.val = a+m) :
    ShallowFrontier.clear (ShallowFrontier.segment u a n).reverse (if m< n then some m else none) = true := ShallowFrontier.clear_under_one_exception u hu a n m bound one

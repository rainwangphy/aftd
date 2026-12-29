import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourSimultaneousCuts
import AFTD.Kb.GameTheoryEconomics.Ef1FourDemandSeparation
import AFTD.Kb.GameTheoryEconomics.Ef1FourActiveSpareAlternation
import AFTD.Kb.GameTheoryEconomics.Ef1FourFiveFaceParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourSharedChainParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourSixAxisParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourTwoErasureFlags
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourCycleWeights

/-!
# ef1_four_connected_upper_flags

Topic: fair_division   Node: ac0b45c02f2b

Provenance: helper lemma. IN-3261, OP-4560, Section 8 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. See the component argument in state/campaigns/ef1_arbitrary_valuations_four_agents/components.md.

In the product test with two blocks of three erasures, join the active three-hole boards through the four-hole boards they refine. For the last two erasures, colors may depend on the component of the incidence graph below the current board. The fifth color must be equivariant. The sixth can even be chosen separately after the product is fixed and the count remains odd. Some six-hole board admits, for every choice of centers, an active chain with all four upper colors distinct.
-/

namespace EfJoined
open EfTests EfBox EfCycle EfParent EfSharedFaces EfAlt Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 13000
variable {n : ℕ}

abbrev TopPaint (n : ℕ) := B n → Col
abbrev SumRule (n : ℕ) := Pos n → Keys n → Bit
abbrev Tint (n : ℕ) := B n → B n → Col

def mix (C : Pos n) (h : SumRule n) (A : Pos n) (T : Keys n) :=
  cube T (fun X => h X T) A C

def d (C : Pos n) (h : SumRule n) (A : Pos n) (T : Keys n) :=
  EfCutParent.boundary T A C h

def om (L : TopPaint n) (C : Pos n) := mix C (low L)

def edge (L U : TopPaint n) (C A : Pos n) (S : Keys n) (p q : Col) :=
  cube S (fun X => step4 L U X S p q) A C

/-- H is constant along an active incidence from a three-hole child to
a four-hole parent, as seen from the board t. -/
def agrees (L : TopPaint n) (H : Tint n) (t : B n) :=
  ∀ (C A : Pos n) (S : Keys n), S.card = 3 → om L C A S ≠ 0 →
    ∀ y, (holes y).card = 4 → Refines (mark A S) y → Refines y t →
      H y t = H (mark A S) t

def fixedOn (L f : TopPaint n) (t : B n) :=
  ∀ (C A : Pos n) (S : Keys n), S.card = 3 → om L C A S ≠ 0 →
    ∀ y, (holes y).card = 4 → Refines (mark A S) y → Refines y t →
      f y = f (mark A S)

variable {C A : Pos n} {T : Keys n} {L U : TopPaint n}

lemma each {h k : SumRule n}
    (e : ∀ (X : Pos n) (S : Keys n), S.card + 1 = T.card →
      Refines (mark X S) (mark A T) → h X S = k X S) :
    d C h A T = d C k A T := by
  refine sum_congr rfl fun i hi => congrArg₂ (· + ·) (e _ _ ?_ ?_) (e _ _ ?_ ?_)
  · rw [card_erase_of_mem hi]; exact Nat.sub_add_cancel (card_pos.mpr ⟨i,hi⟩)
  · have a := mark_refines A (T.erase i) i
    rwa [insert_erase hi] at a
  · rw [card_erase_of_mem hi]; exact Nat.sub_add_cancel (card_pos.mpr ⟨i,hi⟩)
  · have a := mark_refines (Function.update A i (C i)) (T.erase i) i
    rwa [insert_erase hi,mark_update _ _ _ hi] at a

lemma dplus (h k : SumRule n) :
    d C (fun X S => h X S + k X S) A T = d C h A T + d C k A T := by
  unfold d EfCutParent.boundary
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => add_add_add_comm _ _ _ _

lemma dtimes (h : SumRule n) (a : Bit) :
    d C (fun X S => h X S * a) A T = d C h A T * a := by
  simp only [d,EfCutParent.boundary,sum_mul,add_mul]

lemma dzero : d C (fun _ _ => 0) A T = 0 := by
  simp only [d,EfCutParent.boundary,add_zero,sum_const_zero]

lemma dMix (h : SumRule n) :
    d C (mix C h) = mix C (fun X S => ∑ i ∈ S, h X (S.erase i)) := by
  funext X S
  exact (EfCutParent.split S X C h).symm

lemma dd (h : SumRule n) : d C (d C (mix C h)) A T = 0 := by
  rw [dMix,dMix]
  simp only [mix,cube,twice_erase,sum_const_zero]

lemma dom (ht : T.card = 4) : d C (om L C) A T = 0 := by
  rw [om,dMix]
  exact EfDemand.closed L A C T ht

lemma mulMix (h : SumRule n) (a : B n → Bit) :
    (fun X S => mix C h X S * a (mark X S)) =
      mix C (fun X S => h X S * a (mark X S)) := by
  funext X S
  unfold mix cube
  rw [sum_mul]
  refine sum_congr rfl fun R hr => ?_
  dsimp only
  rw [same _ _ _ _ (mem_powerset.mp hr)]

lemma edge_d (p q : Col) :
    edge L U C A T p q =
      d C (fun X S => om L C X S * full (U (mark X S)) (U (mark A T)) p q) A T := by
  have h := mulMix (C := C) (low L) (fun r => full (U r) (U (mark A T)) p q)
  unfold om
  rw [h,dMix]
  refine sum_congr rfl fun R hr => ?_
  unfold step4 color
  dsimp only
  rw [same _ _ _ _ (mem_powerset.mp hr)]

lemma edge_flip (p q : Col) : edge L U C A T p q = edge L U C A T q p := by
  have e : ∀ a b x y : Col, full a b x y = full a b y x := by decide +kernel
  rw [edge_d,edge_d]
  apply each
  intro X S _ _
  rw [e _ _ p q]

def contour (L U : TopPaint n) (C A : Pos n) (T : Keys n) (x y : TopPaint n) :=
  d C (fun X S => edge L U C X S (x (mark X S)) (y (mark X S))) A T

lemma contour_flip (x y : TopPaint n) :
    contour L U C A T x y = contour L U C A T y x := by
  exact each fun _ _ _ _ => edge_flip _ _

lemma cycle (ht : T.card = 5) {x y z : TopPaint n}
    (cx : fixedOn L x (mark A T)) (cy : fixedOn L y (mark A T))
    (cz : fixedOn L z (mark A T)) :
    contour L U C A T x y + contour L U C A T y z = contour L U C A T x z := by
  have face : ∀ i j p q r : Col, full i j p q + full i j q r =
      full i j p r + full i p q r + full j p q r := by decide +kernel
  let f (r : B n) := full (U r) (x r) (y r) (z r)
  let h : SumRule n := fun X S => om L C X S * f (mark X S)
  have cancel : d C (d C h) A T = 0 := by
    dsimp only [h,om]
    rw [mulMix (low L) f,dd]
  rw [← add_zero (contour L U C A T x z),← cancel]
  unfold contour
  rw [← dplus,← dplus]
  apply each
  intro X S k ref
  have hs : S.card = 4 := by omega
  let b := mark X S
  have card : (holes b).card = 4 := by simp only [b,holes_mark,hs]
  rw [edge_d,edge_d,edge_d,← dplus]
  rw [← add_zero (d C h X S),← zero_mul (f b),← dom (L := L) (C := C) (A := X) hs,
      ← dtimes,← dplus,← dplus]
  apply each
  intro Y R s ry
  have size : R.card = 3 := by omega
  by_cases zero : om L C Y R = 0
  · simp only [h,zero,zero_mul,add_zero]
  have a := cx C Y R size zero b card ry ref
  have e := cy C Y R size zero b card ry ref
  have g := cz C Y R size zero b card ry ref
  dsimp only [h,f]
  dsimp only [b] at a e g ⊢
  rw [← a,← e,← g,← mul_add,face]
  simp only [mul_add,add_assoc]

lemma constant (t : B n) (p : Col) : fixedOn (n := n) L (fun _ => p) t :=
  fun _ _ _ _ _ _ _ _ _ => rfl

lemma upFixed {t v : B n} {x : TopPaint n} (h : fixedOn L x t) (r : Refines v t) :
    fixedOn L x v := fun C A S hs ne y hy yr yv => h C A S hs ne y hy yr (yv.trans r)

/-- Change the fifth color separately on components of the active incidence graph. -/
def adjust (L U : TopPaint n) (H : Tint n) (A : Pos n) (S : Keys n) : Bit :=
  if S.card = 5 then
    ∑ i ∈ S, step4 L U A (S.erase i) (U (mark A S)) (H (mark A (S.erase i)) (mark A S))
  else 0

lemma adjust_shift (l : Paints L) (u : Paints U) {H : Tint n}
    (hh : ∀ g y t, Live y → Live t → H (shift g y) (shift g t) = move g (H y t))
    (g : Col) (A : Pos n) (S : Keys n) :
    adjust L U H (move g ∘ A) S = adjust L U H A S := by
  unfold adjust
  split
  · rename_i size
    refine sum_congr rfl fun i hi => ?_
    refine sum_congr rfl fun j hj => ?_
    have a := liveMark A (S := S) (by omega)
    have b := liveMark A (S := S.erase i) (by rw [card_erase_of_mem hi,size]; decide)
    have c := liveMark A (S := (S.erase i).erase j)
      (by rw [card_erase_of_mem hj,card_erase_of_mem hi,size]; decide)
    simp only [low,step_shift l,color,mark_shift,u g _ a,u g _ b,u g _ c,
      hh _ _ _ b a,full_map (move g) (perm g).injective]
  rfl

/-- Endpoint-dependent sums at rank five. -/
lemma cubeContour (x y : TopPaint n) :
    cube T (fun X => ∑ i ∈ T, step4 L U X (T.erase i)
      (x (mark X (T.erase i))) (y (mark X (T.erase i)))) A C =
      contour L U C A T x y := by
  rw [EfCutParent.split T A C (fun X S => step4 L U X S (x (mark X S)) (y (mark X S)))]
  have e (X : Pos n) (S : Keys n) :
      cube S (fun Y => step4 L U Y S (x (mark Y S)) (y (mark Y S))) X C =
        edge L U C X S (x (mark X S)) (y (mark X S)) := by
    refine sum_congr rfl fun R hr => ?_
    dsimp only
    rw [same _ _ _ _ (mem_powerset.mp hr)]
  simp only [e,contour,d]

def topSum (L U : TopPaint n) (H : Tint n) (C A : Pos n) (T : Keys n) (z : TopPaint n) :=
  d C (fun X S => contour L U C X S (fun y => H y (mark X S)) z) A T

lemma atFive {H : Tint n} (hs : T.card = 5) (p : Col)
    (hc : agrees L H (mark A T)) :
    cube T (fun X => step5 L U X T p + adjust L U H X T) A C =
      contour L U C A T (fun y => H y (mark A T)) (fun _ => p) := by
  let a : TopPaint n := fun _ => U (mark A T)
  let b : TopPaint n := fun y => H y (mark A T)
  let c : TopPaint n := fun _ => p
  have sum : contour L U C A T a c + contour L U C A T a b =
      contour L U C A T b c := by
    rw [add_comm,contour_flip a b]
    exact cycle hs hc (constant _ _) (constant _ _)
  rw [← show contour L U C A T a c + contour L U C A T a b =
    contour L U C A T (fun y => H y (mark A T)) (fun _ => p) from sum]
  rw [← cubeContour,← cubeContour]
  unfold cube
  rw [← sum_add_distrib]
  refine sum_congr rfl fun R hr => ?_
  simp only [step5,adjust,if_pos hs,color,same A C R T (mem_powerset.mp hr),a,b,c]

lemma finalChange (H : Tint n) (ht : T.card = 6)
    (hc : ∀ t, (holes t).card = 5 → agrees L H t)
    {z : TopPaint n} (hz : fixedOn L z (mark A T)) (p : Col) :
    topSum L U H C A T (fun _ => p) = topSum L U H C A T z := by
  let b : SumRule n := fun X S => edge L U C X S p (z (mark X S))
  have zero : d C (d C b) A T = 0 := by
    let h : SumRule n := fun X S => step4 L U X S p (z (mark X S))
    have e : b = mix C h := by
      funext X S
      refine sum_congr rfl fun R hr => ?_
      dsimp only [h]
      rw [same X C R S (mem_powerset.mp hr)]
    rw [e,dd]
  rw [← add_zero (topSum L U H C A T (fun _ => p)),← zero]
  unfold topSum
  rw [← dplus]
  apply each
  intro X S k ref
  have hs : S.card = 5 := by omega
  have ct : (holes (mark X S)).card = 5 := by rw [holes_mark,hs]
  exact cycle (x := fun y => H y (mark X S)) (y := fun _ => p) (z := z)
    hs (hc _ ct) (constant _ _) (upFixed hz ref)

lemma top_eq (H : Tint n) (ht : T.card = 6)
    (hc : ∀ t, (holes t).card = 5 → agrees L H t)
    {z : TopPaint n} (hz : fixedOn L z (mark A T)) :
    cube T (fun X => sumSteps L U (mark A T) X + ∑ i ∈ T, adjust L U H X (T.erase i)) A C =
      topSum L U H C A T z := by
  let p := U (mark A T)
  rw [← finalChange H ht hc hz p]
  let h : SumRule n := fun X S => step5 L U X S p + adjust L U H X S
  have e : cube T (fun X => sumSteps L U (mark A T) X + ∑ i ∈ T, adjust L U H X (T.erase i)) A C =
      mix C (fun X S => ∑ i ∈ S, h X (S.erase i)) A T := by
    refine sum_congr rfl fun R hr => ?_
    have m := toFlag L U (patch A C R) T ht
    rw [same A C R T (mem_powerset.mp hr)] at m
    dsimp only
    rw [← m]
    simp only [h,sum_add_distrib,step6,color,same A C R T (mem_powerset.mp hr),p]
  rw [e,← dMix]
  apply each
  intro X S k _
  have hs : S.card = 5 := by omega
  exact atFive hs p (hc _ (by rw [holes_mark,hs]))

lemma extract {h : SumRule n} (nz : d C h A T ≠ 0) :
    ∃ X S, S.card + 1 = T.card ∧ Refines (mark X S) (mark A T) ∧ h X S ≠ 0 := by
  by_contra no
  apply nz
  rw [← dzero (C := C) (A := A) (T := T)]
  apply each
  intro X S k ref
  exact not_ne_iff.mp fun n => no ⟨X,S,k,ref,n⟩

end EfJoined

open EfTests EfBox EfCycle EfParent EfSharedFaces EfAlt EfJoined in
theorem ef1_four_connected_upper_flags {n : ℕ} (L U : TopPaint n) (H : Tint n)
    (l : Paints L) (u : Paints U)
    (hh : ∀ g y t, Live y → Live t → H (shift g y) (shift g t) = move g (H y t))
    (hc : ∀ t, (holes t).card = 5 → agrees L H t) :
    ∃ t : B n, (holes t).card = 6 ∧
      ∀ C : Pos n, ∃ F : Pos n, mark F (holes t) = t ∧ coeff F (holes t) ≠ 0 ∧
      (∀ i ∈ holes t, F i ≠ C i) ∧
      ∀ Z : TopPaint n, fixedOn L Z t →
        topSum L U H C F (holes t) Z ≠ 0 ∧
        ∃ (A : Pos n) (S : Keys n) (y v : B n),
        S.card = 3 ∧ om L C A S ≠ 0 ∧ (holes y).card = 4 ∧ (holes v).card = 5 ∧
        Refines (mark A S) y ∧ Refines y v ∧ Refines v t ∧
        full (U (mark A S)) (U y) (H y v) (Z y) ≠ 0 := by
  obtain ⟨t,size,_,all⟩ :=
    ef1_four_five_face_parity L U l u (adjust L U H) (adjust_shift l u hh)
  refine ⟨t,size,fun C => ?_⟩
  obtain ⟨F,e,nz,diff,h⟩ := all C
  refine ⟨F,e,nz,diff,fun Z hz => ?_⟩
  have z : fixedOn L Z (mark F (holes t)) := by rw [e]; exact hz
  have eq := top_eq (U := U) (C := C) H size hc z
  rw [e] at eq
  rw [eq] at h
  refine ⟨h,?_⟩
  unfold topSum at h
  obtain ⟨V,T,k,ref,non⟩ := extract h
  rw [e] at ref
  have ht : T.card = 5 := by omega
  unfold contour at non
  obtain ⟨Y,R,j,r,active⟩ := extract non
  have hr : R.card = 4 := by omega
  rw [edge_d] at active
  obtain ⟨A,S,i,s,hit⟩ := extract active
  have a := mul_ne_zero_iff.mp hit
  exact ⟨A,S,mark Y R,mark V T,by omega,a.1,by rw [holes_mark,hr],
    by rw [holes_mark,ht],s,r,ref,a.2⟩

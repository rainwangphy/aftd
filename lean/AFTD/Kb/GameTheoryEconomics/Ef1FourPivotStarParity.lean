import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourSixAxisParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourFlagCrossing
import AFTD.Kb.GameTheoryEconomics.Ef1FourTwoErasureFlags
import AFTD.Kb.GameTheoryEconomics.Ef1FourCycleWeights
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity

/-!
# ef1_four_pivot_star_parity

Topic: fair_division   Node: 4c73b2aae12c

Provenance: helper lemma. Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. The source treats three agents and asks about four or more. The two covered seats test is an intermediate step toward ef1_four_vacancy_second_round with three independent observers. Split the six-axis parity by pivot before line cancellation. Experiments 87309, 87311, 87316, 87319, 87321, 87322, 87338.

Take n + 7 items, four colors, and two translation-equivariant colorings L and U of live partial assignments. Fix one permutation per item for converting colors to physical owners. At each board with six holes admitting a completion of nonzero cycle coefficient, suppose that along all erasure flags ending there U at steps three through six strictly maximizes a local score, and each of the last three erasures can change only its owner's score. Then some such board has a pivot slot and a completion of nonzero coefficient assigning its six missing items onto exactly the three other slots. Over all 64 ways to keep each of those items there or move it to the pivot, an odd number of erasure flags have distinct L colors at steps zero through three, distinct U colors at steps three through six, and the last three erasures in three distinct nonpivot slots.
-/

namespace EfSpoke
open EfTests EfBox EfCycle EfParent EfFlag Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 11000

variable {n : ℕ}

/-- A fixed relabeling for each physical item. -/
abbrev Labels (n : ℕ) := EfTests.Item n → Equiv.Perm Col
def owner (D : Labels n) (F : Pos n) (i : EfTests.Item n) := D i (F i)
def center (D : Labels n) (q : Col) : Pos n := fun i => (D i).symm q

/-- On all upper flags ending at p, erasure changes only the score
of the owner of the item and the selected color strictly maximizes score. -/
def localScores (U : B n → Col) (D : Labels n) (p : B n) :=
  ∃ S : B n → Col → ℝ, ∀ (F : Pos n) (a b c d e f : EfTests.Item n),
    mark F {f,e,d,c,b,a} = p →
    let r := mark F {c,b,a}
    let t := mark F {d,c,b,a}
    let w := mark F {e,d,c,b,a}
    best (S r) (U r) ∧ best (S t) (U t) ∧ best (S w) (U w) ∧ best (S p) (U p) ∧
      changeAt (S r) (S t) (owner D F d) ∧ changeAt (S t) (S w) (owner D F e) ∧
      changeAt (S w) (S p) (owner D F f)

def scored (U : B n → Col) (D : Labels n) :=
  ∀ p, (holes p).card = 6 →
    (∃ F, mark F (holes p) = p ∧ coeff F (holes p) ≠ 0) → localScores U D p

def term (L U : B n → Col) (D : Labels n) (p : B n) (q : Col)
    (F : Pos n) (a b c d e f : EfTests.Item n) : Bit :=
  if full (owner D F d) (owner D F e) (owner D F f) q = 1 then
    EfParent.kernel L U p F a b c d e f else 0

def part (L U : B n → Col) (D : Labels n) (p : B n) (q : Col) (F : Pos n) : Bit :=
  ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, term L U D p q F a b c d e f

variable {L U : B n → Col} {p : B n} {D : Labels n}

lemma splitTerm (allowed : localScores U D p) (L : B n → Col)
    (F : Pos n) (a b c d e f : EfTests.Item n) :
    (∑ q, term L U D p q F a b c d e f) = EfParent.kernel L U p F a b c d e f := by
  by_cases eq : mark F {f,e,d,c,b,a} = p
  · by_cases h : upper U F a b c d e f = 0
    · simp only [term,EfParent.kernel,eq,h,mul_zero,ite_self,sum_const_zero]
    obtain ⟨S,hs⟩ := allowed
    obtain ⟨A,B',C',Z,X,Y,W⟩ := hs F a b c d e f eq
    have u := (one_of_full _ _ _ _ h).1
    change full (U (mark F {c,b,a})) (U (mark F {d,c,b,a}))
      (U (mark F {e,d,c,b,a})) (U (mark F {f,e,d,c,b,a})) = 1 at u
    rw [eq] at u
    obtain ⟨j,good,_⟩ := EfFlag.layout A B' C' Z X Y W u
    rw [sum_eq_single j]
    · exact if_pos ((quad_full _ _ _ _).mpr good)
    · intro i _ ne
      exact if_neg (fun hi => ne (unique_pivot good ((quad_full _ _ _ _).mp hi)))
    simp
  simp only [term,EfParent.kernel,if_neg eq,ite_self,sum_const_zero]

lemma splitSteps (allowed : localScores U D p) (L : B n → Col) (F : Pos n) :
    (∑ q, part L U D p q F) = sumSteps L U p F := by
  unfold part sumSteps
  rw [sum_six_comm (n:=n) (fun q => term L U D p q F)]
  simp only [splitTerm allowed]

lemma realize {q : Col} {F : Pos n}
    (h : cube (holes p) (part L U D p q) F (center D q) ≠ 0) :
    mark F (holes p) = p ∧ ∀ x : Col, x ≠ q → ∃ i ∈ holes p, owner D F i = x := by
  unfold cube at h
  obtain ⟨T,hT,ht⟩ := exists_ne_zero_of_sum_ne_zero h
  let H := patch F (center D q) T
  change part L U D p q H ≠ 0 at ht
  unfold part at ht
  obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero ht
  obtain ⟨b,_,hb⟩ := exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨c,_,hc⟩ := exists_ne_zero_of_sum_ne_zero hb
  obtain ⟨d,_,hd⟩ := exists_ne_zero_of_sum_ne_zero hc
  obtain ⟨e,_,he⟩ := exists_ne_zero_of_sum_ne_zero hd
  obtain ⟨f,_,hf⟩ := exists_ne_zero_of_sum_ne_zero he
  unfold term at hf
  split at hf
  · rename_i good
    have layout := (quad_full _ _ _ _).mp good
    have hp : mark H {f,e,d,c,b,a} = p := by
      by_contra n
      exact hf (if_neg n)
    have hs : holes p = {f,e,d,c,b,a} := (congrArg holes hp.symm).trans (holes_mark _ _)
    constructor
    · have markEq : mark F (holes p) = mark H (holes p) := by
        funext i
        by_cases hi : i ∈ holes p
        · simp only [mark,if_pos hi]
        have out : i ∉ T := fun u => hi (mem_powerset.mp hT u)
        simp only [H,mark,if_neg hi,patch,if_neg out]
      rw [markEq,hs]
      exact hp
    intro x hx
    have lift (i : EfTests.Item n) (e : x = owner D H i) : owner D F i = x := by
      by_cases hi : i ∈ T
      · have k : owner D H i = q := by simp [owner,H,patch,hi,center]
        exact (hx (e.trans k)).elim
      simpa only [owner,H,patch,if_neg hi] using e.symm
    rcases EfFlag.four _ _ _ _ x layout with u|u|u|u
    · exact ⟨d,by simp [hs],lift d u⟩
    · exact ⟨e,by simp [hs],lift e u⟩
    · exact ⟨f,by simp [hs],lift f u⟩
    exact (hx u).elim
  exact (hf rfl).elim

end EfSpoke

open EfTests EfBox EfCycle EfParent EfSpoke Finset in
theorem ef1_four_pivot_star_parity {n : ℕ} (L U : B n → Col) (D : Labels n)
    (l : Paints L) (u : Paints U) (scores : scored U D) :
    ∃ (p : B n) (q : Col) (F : Pos n), (holes p).card = 6 ∧
      mark F (holes p) = p ∧ coeff F (holes p) ≠ 0 ∧
      (∀ i ∈ holes p, owner D F i ≠ q) ∧
      (∀ x : Col, x ≠ q → ∃ i ∈ holes p, owner D F i = x) ∧
      cube (holes p) (part L U D p q) F (center D q) ≠ 0 := by
  obtain ⟨p,six,_,nz⟩ := ef1_four_local_parent_degree L U l u
  have ok : localScores U D p := by
    apply scores p six
    have aux := nz
    rw [← anchored (holes p) (sumSteps L U p) (fun _ => 0)] at aux
    obtain ⟨F,_,h⟩ := exists_ne_zero_of_sum_ne_zero aux
    obtain ⟨cf,hc⟩ := mul_ne_zero_iff.mp h
    exact ⟨F,cube_parent hc,cf⟩
  have non : (∑ q, ∑ F, coeff F (holes p) * part L U D p q F) ≠ 0 := by
    rw [sum_comm]
    simp only [← Finset.mul_sum,splitSteps ok]
    exact nz
  obtain ⟨q,_,h⟩ := exists_ne_zero_of_sum_ne_zero non
  rw [← anchored (holes p) (part L U D p q) (center D q)] at h
  obtain ⟨F,_,hf⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨cf,star⟩ := mul_ne_zero_iff.mp hf
  obtain ⟨hp,allSlots⟩ := realize star
  refine ⟨p,q,F,six,hp,cf,?_,allSlots,star⟩
  intro i hi eq
  apply changed star i hi
  exact (D i).injective (eq.trans (by simp [center]))

import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourDemandSeparation
import AFTD.Kb.GameTheoryEconomics.Ef1FourSixAxisParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourSharedChainParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourCycleWeights
import AFTD.Kb.GameTheoryEconomics.Ef1FourTwoErasureFlags

/-!
# ef1_four_simultaneous_cuts

Topic: fair_division   Node: c934e3a132b5

Provenance: helper lemma. IN-3261, OP-4560, Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Step toward ef1_four_two_covered_seats and ef1_four_vacancy_second_round, with three independent observers on four slots. Uniformity of the final label on one product via the cut identity of ef1_four_demand_separation.

Use simultaneous translation of four labels at n+7 positions. Give three equivariant labels L,V,W to every partial assignment with a filled position. A five-dimensional product distinguishes two labels if its sum of four-dimensional edge tests is odd. Those edge tests use distinct L colors at ranks zero through three and distinct V colors at ranks three and four together with the two test labels. On some six-hole board, for every assignment of one endpoint on each axis one can choose a nonzero coefficient assignment of the other endpoints so that, simultaneously for each of the four labels, an odd number of the twelve facets distinguish it from W on that facet.
-/

namespace EfCutParent
open EfTests EfBox EfCycle EfParent EfDemand EfSharedFaces Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
variable {n : ℕ} {L V W : B n → Col}

/-- On the product of six pairs, sum the values on its twelve facets. -/
def boundary (T : Keys n) (F C : Pos n) (f : Pos n → Keys n → Bit) : Bit :=
  ∑ i ∈ T, (f F (T.erase i) + f (Function.update F i (C i)) (T.erase i))

lemma split (T : Keys n) (F C : Pos n) (f : Pos n → Keys n → Bit) :
    cube T (fun A => ∑ i ∈ T, f A (T.erase i)) F C =
      boundary T F C (fun A S => cube S (fun X => f X S) A C) := by
  unfold cube boundary
  rw [sum_comm]
  exact sum_congr rfl (fun i hi => splitCube T i hi (fun X => f X (T.erase i)) F C)

lemma closed (L V : B n → Col) (T : Keys n) (F C : Pos n) (p q : Col) :
    boundary T F C (fun A S => test L V A C S p q) = 0 := by
  unfold EfDemand.test
  rw [← split T F C (fun X S => ∑ j ∈ S, step4 L V X (S.erase j) p q)]
  unfold cube
  exact sum_eq_zero (fun R _ => twice_erase T (fun S => step4 L V (patch F C R) S p q))

/-- A cut separates p from the chosen label of its five-hole board. -/
def side (L V W : B n → Col) (C : Pos n) (p : Col) (A : Pos n) (S : Keys n) : Bit :=
  test L V A C S (W (mark A S)) p

lemma sameBoundary (L V W : B n → Col) (T : Keys n) (F C : Pos n) (ht : T.card = 6)
    (p q : Col) :
    boundary T F C (side L V W C p) = boundary T F C (side L V W C q) := by
  have zero := closed L V T F C p q
  have h (A : Pos n) (i : Item n) (hi : i ∈ T) :
      side L V W C p A (T.erase i) =
        side L V W C q A (T.erase i) + test L V A C (T.erase i) p q := by
    unfold side
    have a := triangle_sum L V A C (T.erase i) (by rw [card_erase_of_mem hi,ht])
      (W (mark A (T.erase i))) p q
    rw [add_assoc] at a
    exact add_right_cancel (a.trans (twice _).symm)
  rw [← add_zero (boundary T F C (side L V W C q)),← zero]
  unfold boundary
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [h _ _ hi,h _ _ hi,add_add_add_comm]

def combine (V W : B n → Col) (s : B n) : Col :=
  if (holes s).card = 5 then W s else V s

lemma valid (v : Paints V) (w : Paints W) : Paints (combine V W) := by
  intro g s hs
  unfold combine
  rw [holes_move]
  split
  · exact w g s hs
  exact v g s hs

lemma one (A C : Pos n) (S : Keys n) (hs : S.card = 5) (p : Col) :
    cube S (fun X => step5 L (combine V W) X S p) A C = side L V W C p A S := by
  refine sum_congr rfl fun R hr => ?_
  refine sum_congr rfl fun i hi => ?_
  have e : color (combine V W) (patch A C R) S = W (mark A S) := by
    simp only [color,same _ _ _ _ (mem_powerset.mp hr),combine,holes_mark,hs,if_true]
  rw [e]
  refine sum_congr rfl fun j hj => ?_
  simp only [color,combine,holes_mark,card_erase_of_mem hj,card_erase_of_mem hi,hs]
  norm_num

lemma equal (L V W : B n → Col) (F C : Pos n) (T : Keys n)
    (ht : T.card = 6) (p : Col) :
    cube T (sumSteps L (combine V W) (mark F T)) F C =
      boundary T F C (side L V W C p) := by
  let a := combine V W (mark F T)
  rw [sameBoundary L V W T F C ht p a]
  have e : cube T (sumSteps L (combine V W) (mark F T)) F C =
      cube T (fun X => ∑ i ∈ T, step5 L (combine V W) X (T.erase i) a) F C := by
    refine sum_congr rfl fun R hr => ?_
    have u := toFlag L (combine V W) (patch F C R) T ht
    rw [same _ _ _ _ (mem_powerset.mp hr)] at u
    rw [← u,step6]
    simp only [color,same F C R T (mem_powerset.mp hr),a]
  rw [e,split T F C (fun A S => step5 L (combine V W) A S a)]
  refine sum_congr rfl fun i hi => ?_
  have h : (T.erase i).card = 5 := by rw [card_erase_of_mem hi,ht]
  exact congrArg₂ (· + ·) (one _ _ _ h _) (one _ _ _ h _)

end EfCutParent

open EfTests EfCycle EfBox EfParent EfCutParent in
theorem ef1_four_simultaneous_cuts {n : ℕ} (L V W : B n → Col)
    (l : Paints L) (v : Paints V) (w : Paints W) :
    ∃ t : B n, (holes t).card = 6 ∧ (∃ j, t j = some 0) ∧
      ∀ C : Pos n, ∃ F : Pos n, mark F (holes t) = t ∧ coeff F (holes t) ≠ 0 ∧
        (∀ i ∈ holes t, F i ≠ C i) ∧
        ∀ p, EfCutParent.boundary (holes t) F C (side L V W C p) ≠ 0 := by
  obtain ⟨t,h,e,k⟩ := ef1_four_six_axis_parity L (combine V W) l (EfCutParent.valid v w)
  refine ⟨t,h,e,fun C => ?_⟩
  obtain ⟨F,a,b,c,d⟩ := k C
  refine ⟨F,a,b,c,fun p z => d ?_⟩
  rw [← equal L V W F C _ h p,a] at z
  exact z

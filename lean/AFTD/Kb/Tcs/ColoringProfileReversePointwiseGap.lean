import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileIndepRecurrence
import AFTD.Kb.Tcs.ColoringProfileRowRecurrence
import AFTD.Kb.Tcs.ColoringProfileRunningToNested
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileTripleEval
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.GraphIndepPoly

/-!
# coloring_profile_reverse_pointwise_gap

Topic: information   Node: 33aa8f26bd53

Provenance: original. Related work: OP-4256, IN-3087. Prescribed unequal channel sizes, toward coloring_profile_nested_shared_optimum. Growth formula from arXiv:2612.27023 Theorem IV.13, bounded-size regime in arXiv:2612.29650 Theorem 11. Reuse the row deletion at a first zero from OP-3937 and the three-row integer exchange from OP-4256. Test the stronger pointwise comparison suggested by experiment 84977. Hit the two private letters of two nearly identical rows, evaluate by row deletion and complete a square in the trial load. This refutes the raw substitution of the actual residual value for a budget.

There exist three finite subsets X,Y,Z of Fin 16 with cardinalities 9,9,8 respectively and X∪Y∪Z equal to the whole set Fin 16. Their intersections XY,XZ,YZ have sizes 8,1,1 and the triple intersection is empty. Put z=1/14. There exist W and W′ from finite subsets of Fin 16 to the reals satisfying ColoringProjection.Rec {X,Y} z W and ColoringProjection.Rec (insert Z {X,Y}) z W′. Here ColoringProjection.Rec F z V is the existing recurrence requiring V(∅)=1 and for every letter x outside a subset A, V(A∪{x})=V(A)−zV(A∖N_F(x)), where N_F(x) is the union of all rows of F containing x. The same functions satisfy W(X∪Y)=(1−z)²−8z and W′(univ)=(1−6z)(1−8z)−2z. For every natural j≤8 one has W′(univ)<(1−8z+jz)(W(X∪Y)+jz)−jz.
-/

namespace RawGap
open Finset ColoringProjection ColoringScan

def core : Finset (Fin 16) := {0,1,2,3,4,5,6,7}
def X : Finset (Fin 16) := insert 8 core
def Y : Finset (Fin 16) := insert 9 core
def Z : Finset (Fin 16) := {8,9,10,11,12,13,14,15}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma old {W : Finset (Fin 16) → ℝ} (r : Rec {X,Y} (1/14) W) :
    W (X ∪ Y) = (1-1/14)^2 - 8*(1/14) := by
  have one : W {9} = 1-1/14 := by
    simpa [r.1] using r.2 ∅ 9 (notMem_empty _)
  have gone (x : Fin 16) (hx : x ∈ core) :
      W ((X ∪ Y) \ N {X,Y} x) = 1 := by
    have sub : X ∪ Y ⊆ N {X,Y} x :=
      union_subset (includeN (mem_insert_self _ _) (show x ∈ X from mem_insert_of_mem hx))
        (includeN (mem_insert_of_mem (mem_singleton_self _)) (show x ∈ Y from mem_insert_of_mem hx))
    rw [sdiff_eq_empty_iff_subset.mpr sub,r.1]
  have row : W (X ∪ Y) = W ((X ∪ Y) \ X) -
      (1/14) * ∑ x ∈ (X ∪ Y) ∩ X, W ((X ∪ Y) \ N {X,Y} x) :=
    coloring_profile_row_recurrence (F := {X,Y}) r.2 _ X (mem_insert_self _ _)
  have rest : (X ∪ Y) \ N {X,Y} 8 = {9} := by decide
  rw [row,show (X ∪ Y) \ X = {9} by decide,inter_eq_right.mpr subset_union_left]
  change W {9} - 1/14 * (∑ x ∈ insert 8 core, W ((X ∪ Y) \ N {X,Y} x)) = _
  rw [sum_insert (show (8 : Fin 16) ∉ core by decide),rest,one,sum_congr rfl gone,
    sum_const,nsmul_eq_mul,show core.card = 8 by decide]
  norm_num

end RawGap

open Finset ColoringProjection in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem coloring_profile_reverse_pointwise_gap :
    ∃ X Y Z : Finset (Fin 16),
      X.card = 9 ∧ Y.card = 9 ∧ Z.card = 8 ∧ (X ∩ Y).card = 8 ∧
      (X ∩ Z).card = 1 ∧ (Y ∩ Z).card = 1 ∧ X ∩ Y ∩ Z = ∅ ∧ X ∪ Y ∪ Z = univ ∧
      ∃ W W' : Finset (Fin 16) → ℝ,
        Rec {X,Y} (1/14) W ∧ Rec (insert Z {X,Y}) (1/14) W' ∧
        W (X ∪ Y) = (1-1/14)^2 - 8*(1/14) ∧
        W' univ = (1-6*(1/14))*(1-8*(1/14)) - 2*(1/14) ∧
        ∀ j : ℕ, j ≤ 8 → W' univ <
          (1-8*(1/14)+(j:ℝ)*(1/14))*(W (X ∪ Y)+(j:ℝ)*(1/14)) - (j:ℝ)*(1/14) := by
  let X := RawGap.X
  let Y := RawGap.Y
  let Z := RawGap.Z
  obtain ⟨W,_,hr⟩ := coloring_profile_indep_recurrence ({X,Y} : Finset (Finset (Fin 16))) (1/14)
  obtain ⟨W',ev,hr'⟩ := coloring_profile_indep_recurrence (insert Z {X,Y}) (1/14)
  have val := ev.trans (coloring_profile_triple_eval Z X Y (by decide) (1/14))
  have exactNew : W' univ = (1-6*(1/14))*(1-8*(1/14)) - 2*(1/14) := by
    rw [val,show (Z \ (X ∪ Y)).card = 6 by decide,
      show (X \ (Z ∪ Y)).card = 0 by decide,show (Y \ (Z ∪ X)).card = 0 by decide,
      show (Z ∩ X ∩ Y).card = 0 by decide,show ((X ∩ Y) \ Z).card = 8 by decide,
      show ((Z ∩ Y) \ X).card = 1 by decide,show ((Z ∩ X) \ Y).card = 1 by decide]
    norm_num
  have exactOld := RawGap.old (W := W) hr
  refine ⟨X,Y,Z,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,W,W',hr,hr',exactOld,exactNew,?_⟩
  intro j _
  rw [exactNew,exactOld]
  nlinarith only [sq_nonneg (28*(j:ℝ)-55)]

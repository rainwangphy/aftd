import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionWindow
import AFTD.Kb.Tcs.ColoringProfileProjectionDeficit
import AFTD.Kb.Tcs.ColoringProfileProjectionTangent
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.ColoringProfileProjectionUnit
import AFTD.Kb.Tcs.ColoringProfileProjectionReversed
import AFTD.Kb.Tcs.ColoringProfileProjectionExpansion
import AFTD.Kb.Tcs.ColoringProfileProjectionStep

/-!
# coloring_profile_projection_ordered

Topic: information   Node: 0b25d055b02a

Provenance: original. Related work: OP-4256, IN-3388. Toward coloring_profile_nested_shared_optimum. The growth formula of arXiv:2612.27023 and the bounded-size large-family theorem of arXiv:2612.29650 Theorem 11 motivate a comparison for unequal row sizes. The three-row result coloring_profile_three_nested handles an empty prefix, and coloring_profile_projection_window left two possible obstructions for an earlier family. This theorem removes both for the ordered-load bound. Literature rechecked on 2026-12-29.

Let n be a natural number, F a finite family of subsets of Fin n, and R,S,T three more subsets of Fin n. Suppose IsGraphIndepRadius holds at r for coloring_profile_covered_graph of F after inserting R,S,T. Suppose z>0, ColoringProjection.Budget z F E holds and every member of F has cardinality at most that of R. Write s,t,u for z times the respective cardinalities of R,S,T. Assume 2z≤s≤t≤u<1 and ColoringHigh.tests z E s t u. The latter requires E+l≤(1−s+l)((1−t+k)(1−u+k)−k+l) for all nonnegative integer multiples l,k of z with l≤k, l≤s, k≤t and k≤u. Then z≤r.
-/

open Finset ColoringProjection ColoringHigh in
theorem coloring_profile_projection_ordered {n : ℕ} {F : Finset (Finset (Fin n))}
    {R S T : Finset (Fin n)} {z E r : ℝ}
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert T (insert S (insert R F)))) r)
    (zp : 0 < z) (bd : Budget z F E)
    (sizes : ∀ U ∈ F, U.card ≤ R.card) :
    let s := (R.card:ℝ)*z
    let t := (S.card:ℝ)*z
    let u := (T.card:ℝ)*z
    2*z ≤ s → s ≤ t → t ≤ u → u < 1 → tests z E s t u → z ≤ r := by
  intro s t u sz st tu ul test
  by_contra! lt
  rcases coloring_profile_projection_window hr zp bd lt sz st tu ul test with
    ⟨_,unit,_⟩|⟨_,_,⟨j,gj,sj,tl,th,gap,edge,_⟩,_⟩
  · exact lt.not_ge (coloring_profile_projection_unit hr zp bd sizes sz st tu ul unit)
  exact lt.not_ge (coloring_profile_projection_reversed hr zp bd gj sz st tu ul test sj tl th gap edge)

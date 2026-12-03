import AFTD.Prelude
import AFTD.Kb.Tcs.CubeCechFaces
import AFTD.Kb.Tcs.FiniteFaceElementaryCollapse
import AFTD.Kb.Tcs.HammingSkewGeneralBound
import AFTD.Kb.Tcs.CubeRipsInducedCollapseOfCloseSkewBound
import AFTD.Kb.Tcs.FiniteFaceCollapseRestrictToVertices
import AFTD.Kb.Tcs.CubeEvenCechCollapsibleTwoPowSubOne
import AFTD.Kb.Tcs.CubeEvenCechCollapseLowerBound

/-!
# cube_even_cech_collapsibility

Topic: combinatorics   Node: cf160fe25cd9

Provenance: formalization of a published result. Source: Adams, Shukla and Singh, Čech complexes of hypercube graphs, Question 7.4, https://arxiv.org/pdf/2212.05871, even clause.

For all natural numbers n and k with k < n, the least natural number d for which the binary cube Čech face family cube_cech_faces n (2*k) collapses to the void family by finitely many elementary d-collapses is 2^(k+1)-1. Here the faces fit in a single closed radius-k Hamming ball, and an elementary d-collapse removes a free face of at most d vertices together with all its cofaces.
-/

theorem cube_even_cech_collapsibility (n k : ℕ) (hn : k < n) :
    IsLeast {d : ℕ | Relation.ReflTransGen (finite_face_elementary_collapse d) (cube_cech_faces n (2 * k)) ∅} (2 ^ (k + 1) - 1) := by
  refine ⟨cube_even_cech_collapsible_two_pow_sub_one n k hn, ?_⟩
  intro d hd
  exact cube_even_cech_collapse_lower_bound n k d hn hd

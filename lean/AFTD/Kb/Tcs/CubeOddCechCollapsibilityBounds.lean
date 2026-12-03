import AFTD.Prelude
import AFTD.Kb.Tcs.CubeCechFaces
import AFTD.Kb.Tcs.FiniteFaceElementaryCollapse
import AFTD.Kb.Tcs.HammingSkewGeneralBound
import AFTD.Kb.Tcs.CubeRipsInducedCollapseOfCloseSkewBound
import AFTD.Kb.Tcs.FiniteFaceCollapseRestrictToVertices
import AFTD.Kb.Tcs.CubeOddCechCollapsibleTwoPowSubTwo
import AFTD.Kb.Tcs.CubeOddCechCollapseLowerBound

/-!
# cube_odd_cech_collapsibility_bounds

Topic: combinatorics   Node: b0838c2a34b3

Provenance: original. Related work: Original replacement bounds for Adams, Shukla and Singh, Čech complexes of hypercube graphs, Question 7.4, https://arxiv.org/pdf/2212.05871, odd clause. The independent domination bound is classical (Jha, https://doi.org/10.1080/09728600.2012.12088957).

For all natural numbers k and n with n at least k+2, let m=k+2 and h=floor(log base 2 of m+1). There exists a least natural number d such that the odd-scale binary cube Čech face family cube_cech_faces n (2*k+1) reduces to the void family by finitely many elementary d-collapses. This d lies inclusively between 2^m-2^(m-h)-1 and 2^m-2.
-/

theorem cube_odd_cech_collapsibility_bounds (n k : ℕ) (hn : k + 2 ≤ n) :
    ∃ d : ℕ, IsLeast {b : ℕ | Relation.ReflTransGen (finite_face_elementary_collapse b) (cube_cech_faces n (2 * k + 1)) ∅} d ∧
      2 ^ (k + 2) - 2 ^ (k + 2 - Nat.log2 (k + 3)) - 1 ≤ d ∧ d ≤ 2 ^ (k + 2) - 2 := by
  classical
  have hu := cube_odd_cech_collapsible_two_pow_sub_two k n hn
  have he : ∃ d : ℕ, Relation.ReflTransGen (finite_face_elementary_collapse d)
      (cube_cech_faces n (2*k+1)) ∅ := ⟨_,hu⟩
  refine ⟨Nat.find he, ⟨Nat.find_spec he, ?_⟩, ?_, Nat.find_min' he hu⟩
  · intro b hb
    exact Nat.find_min' he hb
  · exact cube_odd_cech_collapse_lower_bound k n _ hn (Nat.find_spec he)

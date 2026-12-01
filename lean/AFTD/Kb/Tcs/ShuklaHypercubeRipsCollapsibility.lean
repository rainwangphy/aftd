import AFTD.Prelude
import AFTD.Kb.Tcs.CubeRipsFaces
import AFTD.Kb.Tcs.FiniteFaceElementaryCollapse
import AFTD.Kb.Tcs.CubeRipsFacesCollapsibleTwoPow
import AFTD.Kb.Tcs.CubeRipsFacesCollapseLowerBound
import AFTD.Kb.Tcs.AntipodalCloseSkewSystemExists

/-!
# shukla_hypercube_rips_collapsibility

Topic: combinatorics   Node: ce2c0c88070a

Provenance: formalization of a published result. Source: Samir Shukla, On Vietoris–Rips complexes (with scale 3) of hypercube graphs, SIAM J. Discrete Math., https://doi.org/10.1137/22M1481440. S. Selvaraja, arXiv:2611.20820v1, Conjecture 1.1 and §2.2(b).

For all natural numbers n and r with 1 ≤ r < n, the least natural number d for which the Vietoris–Rips face family of the binary n-cube at Hamming scale r can be reduced to the void family by finitely many elementary d-collapses is 2^r. Here the initial family is cube_rips_faces n r, each step satisfies finite_face_elementary_collapse d and the void family has no faces.
-/

theorem shukla_hypercube_rips_collapsibility (n r : ℕ) (hr : 1 ≤ r) (hn : r < n) :
    IsLeast {d : ℕ | Relation.ReflTransGen (finite_face_elementary_collapse d)
      (cube_rips_faces n r) ∅} (2 ^ r) := by
  exact ⟨cube_rips_faces_collapsible_two_pow n r hr hn,
    fun d hd => cube_rips_faces_collapse_lower_bound n r hr hn d hd⟩

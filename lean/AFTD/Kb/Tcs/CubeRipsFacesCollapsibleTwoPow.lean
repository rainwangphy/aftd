import AFTD.Prelude
import AFTD.Kb.Tcs.CubeRipsFaces
import AFTD.Kb.Tcs.FiniteFaceElementaryCollapse
import AFTD.Kb.Tcs.CubeRipsCollapseOfCloseSkewBound
import AFTD.Kb.Tcs.Op1859CloseSkewBound
import AFTD.Kb.Tcs.HammingCloseSkewSystem

/-!
# cube_rips_faces_collapsible_two_pow

Topic: combinatorics   Node: 843d296cb3e1

Provenance: helper lemma. step towards shukla_hypercube_rips_collapsibility

For all n and r with 1 ≤ r < n, the Vietoris-Rips face complex of the n-dimensional binary hypercube at Hamming scale r reduces to the empty family by a finite sequence of elementary (2^r)-collapses.
-/

/-- The Vietoris-Rips complex of the n-cube at scale r reduces to ∅ via elementary (2^r)-collapses. -/
theorem cube_rips_faces_collapsible_two_pow (n r : ℕ) (hr : 1 ≤ r) (hn : r < n) :
    Relation.ReflTransGen (finite_face_elementary_collapse (2 ^ r)) (cube_rips_faces n r) ∅ := by
  apply cube_rips_collapse_of_close_skew_bound n r hr hn
  exact fun _ v w h => op_1859_close_skew_bound hn hr v w h

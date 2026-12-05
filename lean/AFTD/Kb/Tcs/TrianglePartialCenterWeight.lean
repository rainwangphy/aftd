import AFTD.Prelude
import AFTD.Kb.Tcs.NormalizedTriangleSupportProfile
import AFTD.Kb.Tcs.TransversalSupportMomentTableLowerBound

/-!
# triangle_partial_center_weight

Topic: combinatorics   Node: 6d79757e93f0

Provenance: helper lemma. Normalized minimal-cover support coordinates for the two optimizations in arXiv:2612.00371v1, Theorem 7.11.

Discard the singleton fourth-row support and all disallowed supports when evaluating the minimal-cover polynomials. With w for the first three rows, v for all four and z the singleton fourth-row mass before discarding, the objective is w+(v−w)exp(−z).
-/

open Finset TransversalMoments TriangleMomentCertificate

noncomputable def triangle_partial_center_weight (x : Finset (Fin 4) → ℝ) : ℝ := let y := fun S => if S ∈ TriangleMomentCertificate.actual then x S else 0
  let w := TransversalMoments.psi TriangleMomentCertificate.triangle y
  let v := TransversalMoments.psi Finset.univ y
  w+(v-w)*Real.exp (-(x {3}))

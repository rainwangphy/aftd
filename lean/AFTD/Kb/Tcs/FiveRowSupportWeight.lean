import AFTD.Prelude
import AFTD.Kb.Tcs.AdmissibleFiveRowSupportProfile
import AFTD.Kb.Tcs.TransversalSupportMomentTableLowerBound

/-!
# five_row_support_weight

Topic: combinatorics   Node: fced76345259

Provenance: helper lemma. Normalized minimal-cover support coordinates for the two optimizations in arXiv:2612.00371v1, Theorem 7.11.

Evaluate the minimal-cover polynomial over all five labeled rows after setting the masses of the empty support and supports of size above three to zero.
-/

open Finset TransversalMoments FiveListSymmetricCertificate

noncomputable def five_row_support_weight (x : Finset (Fin 5) → ℝ) : ℝ := TransversalMoments.psi Finset.univ (fun S => if S ∈ FiveListSymmetricCertificate.classes then x S else 0)

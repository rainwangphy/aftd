import AFTD.Prelude
import AFTD.Kb.Tcs.SchurPhaseEta
import AFTD.Kb.Tcs.SchurTriangleExponent

/-!
# schur_triangle_atom

Topic: quantum   Node: b318bab9b0f9

Provenance: helper lemma. step towards schur_full_order_linear_deficit

schur_triangle_atom a i is the i-th coordinate of the a-th atom of the six-atom triangle gadget: the six atoms are the permutations of the sixth-root triangle (1, zeta, conj zeta) with zeta = exp(i*pi/3), normalized at coordinate 0 and completed by the three chord phases y_jk = (z_j - z_k)/|z_j - z_k|; every coordinate is a power of schur_phase_eta given by schur_triangle_exponent.
-/

open scoped BigOperators in
/-- The a-th triangle-gadget atom in ℂ^6: coordinate i is schur_phase_eta to the power schur_triangle_exponent i a. -/
noncomputable def schur_triangle_atom (a : Fin 6) (i : Fin 6) : ℂ := schur_phase_eta ^ (schur_triangle_exponent i a)

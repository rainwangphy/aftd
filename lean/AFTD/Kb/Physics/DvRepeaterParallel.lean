import AFTD.Prelude
import AFTD.Kb.Physics.DvSpLargeSchmidt

/-!
# dv_repeater_parallel

Topic: quantum_mechanics   Node: 4e9a0225c1b1

Provenance: formalization of a published result. Source: arXiv:2612.01750, Eq. (43)

For an integer width k and link concurrence c, the parallel output concurrence P_k(c) equals 2 sqrt(t(1-t)) with t = max(1/2, L(c)^k) where L(c) is the Schmidt probability.
-/

/-- Discrete-variable parallel concentration map for k parallel links of concurrence c. -/
noncomputable def dv_repeater_parallel (k : ℕ) (c : ℝ) : ℝ :=
  let t := max (1/2 : ℝ) ((dv_sp_large_schmidt c) ^ k)
  2 * Real.sqrt (t * (1 - t))

import AFTD.Prelude
import AFTD.Kb.Physics.DvSpLargeSchmidt

/-!
# dv_sp_parallel

Topic: quantum_mechanics   Node: 664791e28f21

Provenance: original. Related work: He, Hou, Shu and Zhao, arXiv:2612.01750v1, Theorem 4.21 and Corollary 4.28; Hu et al., Science Advances 11, eadt2404 (2025), supplement §S2.

For real a,b put p equal to the larger of 1/2 and the product of dv_sp_large_schmidt a and dv_sp_large_schmidt b. The value is 2 sqrt(p(1-p)). This gives the binary discrete-variable concentration rule on concurrence inputs.
-/

noncomputable def dv_sp_parallel (a b : ℝ) : ℝ :=
  let p := max (1/2 : ℝ) (dv_sp_large_schmidt a * dv_sp_large_schmidt b)
  2 * Real.sqrt (p*(1-p))

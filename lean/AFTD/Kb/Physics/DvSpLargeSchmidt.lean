import AFTD.Prelude

/-!
# dv_sp_large_schmidt

Topic: quantum_mechanics   Node: 572a23543332

Provenance: original. Related work: He, Hou, Shu and Zhao, arXiv:2612.01750v1, Theorem 4.21 and Corollary 4.28; Hu et al., Science Advances 11, eadt2404 (2025), supplement §S2.

The real function taking c to (1+sqrt(1-c^2))/2, the larger Schmidt probability for a pure two-qubit link of concurrence c in [0,1].
-/

noncomputable def dv_sp_large_schmidt (c : ℝ) : ℝ := (1 + Real.sqrt (1 - c^2)) / 2

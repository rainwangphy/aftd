import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.DvSpParallel

/-!
# dv_sp_concurrence_eval

Topic: quantum_mechanics   Node: 6ebf21006747

Provenance: original. Related work: He, Hou, Shu and Zhao, arXiv:2612.01750v1, Theorem 4.21 and Corollary 4.28; Hu et al., Science Advances 11, eadt2404 (2025), supplement §S2.

Evaluate the homogeneous concurrence map of a binary series-parallel tree recursively, using the real input c at every leaf, multiplication at a series node and dv_sp_parallel of the child outputs at a parallel node.
-/

noncomputable def dv_sp_concurrence_eval (H : SeriesParallelTree) (c : ℝ) : ℝ :=
  match H with
  | .leaf => c
  | .series A B => dv_sp_concurrence_eval A c * dv_sp_concurrence_eval B c
  | .parallel A B => dv_sp_parallel (dv_sp_concurrence_eval A c) (dv_sp_concurrence_eval B c)

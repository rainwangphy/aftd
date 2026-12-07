import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.DvSpConcurrenceEval

/-!
# dv_sp_inverse_window_input

Topic: quantum_mechanics   Node: c1fd3d1baf7f

Provenance: original. Related work: AFTD OP-3077. He, Hou, Shu and Zhao, arXiv:2612.01750, Lemma 4.20 and Theorem 4.27. Hu et al., Science Advances 11, eadt2404 (2025), supplement §S2.

For a finite binary series-parallel motif H, a natural depth n and a real output target y, take the real infimum of the inputs in [0,1] whose output after n iterations of the homogeneous DV concurrence map of H is at least y.
-/

noncomputable def dv_sp_inverse_window_input (H : SeriesParallelTree) (n : ℕ) (y : ℝ) : ℝ := sInf {t : ℝ | t ∈ Set.Icc 0 1 ∧ y ≤ ((dv_sp_concurrence_eval H)^[n]) t}

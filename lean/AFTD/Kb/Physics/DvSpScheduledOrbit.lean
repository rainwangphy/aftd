import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.DvSpConcurrenceEval

/-!
# dv_sp_scheduled_orbit

Topic: quantum_mechanics   Node: b76eb5f55982

Provenance: original. Related work: AFTD OP-3077. He, Hou, Shu and Zhao, arXiv:2612.01750, Lemma 4.20 and Theorem 4.27. Hu et al., Science Advances 11, eadt2404 (2025), supplement §S2.

For a sequence H of finite binary series-parallel motifs and any real initial input c, return the sequence with value c at zero and value dv_sp_concurrence_eval (H n) applied to the preceding value at step n+1.
-/

noncomputable def dv_sp_scheduled_orbit (H : ℕ → SeriesParallelTree) (c : ℝ) : ℕ → ℝ := Nat.rec c (fun n x => dv_sp_concurrence_eval (H n) x)

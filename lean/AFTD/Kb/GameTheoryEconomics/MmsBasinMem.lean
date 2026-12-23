import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsBasin

/-!
# mms_basin_mem

Topic: fair_division   Node: b40ccadf1a0c

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

Membership in the basin of i is equivalent to reaching i after some natural number of iterations.
-/

theorem mms_basin_mem {n : ℕ} {i x : Fin n} {f : Fin n → Fin n} :
    x ∈ mms_basin f i ↔ ∃ k : ℕ, f^[k] x = i := by
  classical
  simp [mms_basin]

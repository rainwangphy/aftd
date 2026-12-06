import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.G3Vertex
import AFTD.Kb.GameTheoryEconomics.G3AdamStrategy

/-!
# g3_mem_at

Topic: combinatorial_games   Node: 50fc7b37891e

Provenance: formalization of a published result. Source: arXiv:2611.38855 Definition 2.5

The memory state sequence g3_mem_at σ p : ℕ → M along a sequence of vertices p starts at σ.init and updates at step n + 1 by σ.step applied to the previous memory state and the edge (p n, p (n + 1)).
-/

/-- Accumulated memory state along a play under strategy σ. -/
def g3_mem_at {M : Type*} (σ : G3AdamStrategy M) (p : ℕ → G3Vertex) : ℕ → M
| 0 => σ.init
| n + 1 => σ.step (g3_mem_at σ p n) (p n) (p (n + 1))

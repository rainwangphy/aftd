import AFTD.Prelude
import AFTD.Kb.Tcs.VertexIsoperimetricProfile

/-!
# isoperimetricRecurrenceSeq

Topic: combinatorics   Node: 276a7bdb6a53

Provenance: formalization of a published result. Source: arXiv:2612.06458 Sec. 2, Eq. (3)

The sequence x_t for t ≥ 1 defined by x_1 = 1 and x_{t+1} = min(|V|, x_t + Φ_G(x_t) + 1).
-/

/-- The isoperimetric recurrence sequence x_t defined by x_1 = 1 and x_{t+1} = min(N, x_t + Φ(x_t) + 1). -/
def isoperimetricRecurrenceSeq {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → ℕ
| 0 => 1
| t + 1 => min (Fintype.card V) (isoperimetricRecurrenceSeq G t + vertexIsoperimetricProfile G (isoperimetricRecurrenceSeq G t) + 1)

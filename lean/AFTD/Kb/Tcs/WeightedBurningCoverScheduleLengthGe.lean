import AFTD.Prelude
import AFTD.Kb.Tcs.IsWeightedBurningCoverSchedule
import AFTD.Kb.Tcs.VertexWeightedBurningNumber
import AFTD.Kb.Tcs.DirectedWeightedDist

/-!
# weighted_burning_cover_schedule_length_ge

Topic: graphs   Node: 0be8a06fbf8c

Provenance: helper lemma. Sanity lemma for the schedule predicate used in the statement of OP-2881.

Every list s that is a burning schedule in covering form (IsWeightedBurningCoverSchedule G w s) has length at least the vertex-weighted burning number of (G, w): no output of an approximation algorithm can beat the optimum, so ratio 1 means optimal.
-/

theorem weighted_burning_cover_schedule_length_ge {V : Type*} (G : SimpleGraph V) (w : V → ℕ+) (s : List V)
    (h : IsWeightedBurningCoverSchedule G w s) : vertex_weighted_burning_number G w ≤ s.length := by
  unfold vertex_weighted_burning_number
  exact Nat.sInf_le ⟨fun i => s.get i, h⟩

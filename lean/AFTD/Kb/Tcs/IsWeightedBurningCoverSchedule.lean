import AFTD.Prelude
import AFTD.Kb.Tcs.DirectedWeightedDist

/-!
# IsWeightedBurningCoverSchedule

Topic: graphs   Node: fcd7aac21121

Provenance: formalization of a published result. Source: arXiv:2612.02839 (Vertex-Weighted Graph Burning: Bounds and Algorithms), Definition 2.1 with Lemma 2.5: a sequence of B sources activates every vertex within B rounds exactly when every vertex v lies within directed weighted distance B - i of the i-th source (sources 1-indexed there).

Burning schedules of vertex-weighted graph burning in covering form. With V : Type* implicit, it takes, in this order, a simple graph G on V, vertex weights w : V → ℕ+ and a list s : List V (the sources of rounds 1, 2, ..., s.length, position i of the list, counted from 0, being the source of round i+1), and returns the proposition: for every vertex v : V there is a position i : Fin s.length such that directed_weighted_dist G w (s.get i) v ≤ s.length - 1 - i (the natural-number subtraction s.length - 1 - i.val, cast to ℕ∞). That is, the fire started at the source of round i+1 reaches v by the last round s.length. This is the same covering condition as in the knowledge-base definition vertex_weighted_burning_number, with the sequence given as a list.
-/

def IsWeightedBurningCoverSchedule {V : Type*} (G : SimpleGraph V) (w : V → ℕ+) (s : List V) : Prop :=
  ∀ v : V, ∃ i : Fin s.length,
    directed_weighted_dist G w (s.get i) v ≤ ((s.length - 1 - i.val : ℕ) : ℕ∞)

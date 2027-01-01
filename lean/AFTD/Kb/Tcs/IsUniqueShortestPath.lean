import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphWalkWeight
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# is_unique_shortest_path

Topic: graphs   Node: 868c4805d9c3

Provenance: formalization of a published result. Source: scout/2612-47691-weighted-distance-preservers-via-four-path-tail-swaps.md:182

In a directed graph with edge weights w, a simple path p from s to t is the unique shortest path between s and t if every other simple path from s to t has strictly greater total edge weight.
-/

/-- A simple path is a unique shortest path between its endpoints if every other simple path between the same endpoints has strictly greater total edge weight. -/
def is_unique_shortest_path {α : Type*} (D : Digraph α) (w : α → α → ℝ) (p : List α) (s t : α) : Prop := (p ≠ [] ∧ p.head? = some s ∧ p.getLast? = some t ∧ p.IsChain D.Adj ∧ p.Nodup) ∧
   ∀ q, (q ≠ [] ∧ q.head? = some s ∧ q.getLast? = some t ∧ q.IsChain D.Adj ∧ q.Nodup) →
     q ≠ p → digraph_walk_weight w p < digraph_walk_weight w q

import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GraphDominatedVertices

/-!
# indicated_domination_game_turns

Topic: combinatorial_games   Node: 821dff18519a

Provenance: helper lemma. Helper (fuel recursion) for indicated_domination_game_number, arXiv:2611.38026 (The Heawood graph and the indicated domination game), Section 1.

indicated_domination_game_turns G fuel D, for a finite graph G on a Fintype V with decidable equality and decidable adjacency, fuel : ℕ and D : Finset V (the set of vertices dominated so far), is defined by recursion on fuel: it is 0 when fuel = 0, and 0 when every vertex lies in D (the complement Dᶜ is empty); otherwise, for fuel = f + 1, it is 1 + the minimum (Finset.inf') over the vertices v of the complement Dᶜ of the maximum (Finset.sup) over the vertices u in the closed neighbourhood graph_dominated_vertices G {v} of v of indicated_domination_game_turns G f (D ∪ graph_dominated_vertices G {u}). It is the number of turns of the indicated domination game from a position with dominated set D under optimal play, when at most fuel turns remain: Dominator indicates an undominated vertex v and minimises, Staller selects a vertex u of N[v] and maximises.
-/

def indicated_domination_game_turns {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → Finset V → ℕ | 0, _ => 0 | fuel + 1, D => if h : Dᶜ.Nonempty then 1 + Dᶜ.inf' h (fun v => (graph_dominated_vertices G {v}).sup (fun u => indicated_domination_game_turns G fuel (D ∪ graph_dominated_vertices G {u}))) else 0

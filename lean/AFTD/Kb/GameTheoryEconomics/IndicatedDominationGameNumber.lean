import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IndicatedDominationGameTurns
import AFTD.Kb.GameTheoryEconomics.GraphDominatedVertices

/-!
# indicated_domination_game_number

Topic: combinatorial_games   Node: 913babdc63fe

Provenance: formalization of a published result. Source: arXiv:2611.38026 (The Heawood graph and the indicated domination game), Section 1, definition of the indicated domination game and of the indicated domination number (recalled there from the paper that introduced the game). The Lean keeps only the dominated set as the position, which determines the game.

The indicated domination number of a finite graph G on a Fintype V with decidable equality and decidable adjacency: the number of turns of the indicated domination game under optimal play, defined as indicated_domination_game_turns G (Finset.univ : Finset V).card ∅ (fuel equal to the number of vertices, starting from the empty dominated set). In the game, if D is the set of vertices dominated by the vertices selected so far, Dominator indicates a vertex v outside D, Staller selects a vertex u in the closed neighbourhood N[v], and D becomes D ∪ N[u]; play ends when every vertex is dominated; Dominator minimises the number of turns and Staller maximises it. indicated_domination_game_turns G fuel D, for a finite graph G on a Fintype V with decidable equality and decidable adjacency, fuel : ℕ and D : Finset V (the set of vertices dominated so far), is defined by recursion on fuel: it is 0 when fuel = 0, and 0 when every vertex lies in D (the complement Dᶜ is empty); otherwise, for fuel = f + 1, it is 1 + the minimum (Finset.inf') over the vertices v of the complement Dᶜ of the maximum (Finset.sup) over the vertices u in the closed neighbourhood graph_dominated_vertices G {v} of v of indicated_domination_game_turns G f (D ∪ graph_dominated_vertices G {u}). Every turn dominates at least the indicated vertex, so as many units of fuel as there are vertices are enough.
-/

def indicated_domination_game_number {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ := indicated_domination_game_turns G (Finset.univ : Finset V).card ∅

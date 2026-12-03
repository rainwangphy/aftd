import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LegalDominatingSequence
import AFTD.Kb.GameTheoryEconomics.GraphDominatedVertices

/-!
# grundy_domination_num

Topic: combinatorial_games   Node: cdffc6c315fc

Provenance: formalization of a published result. Source: arXiv:2611.38026 (The Heawood graph and the indicated domination game), Section 1, definition of a legal dominating sequence and of the Grundy domination number.

The Grundy domination number of a finite graph G on a Fintype V with decidable equality and decidable adjacency: the supremum sSup in ℕ of the set of lengths of legal dominating sequences of G, written as the image List.length '' {l : List V | legal_dominating_sequence G l}. A legal dominating sequence is a list of vertices in which every term dominates at least one vertex not dominated by the earlier terms (its closed neighbourhood is not contained in the union of the closed neighbourhoods of the earlier terms) and whose terms together dominate every vertex. The terms of such a list are distinct, so the lengths are bounded by the number of vertices and the supremum is a maximum.
-/

noncomputable def grundy_domination_num {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ := sSup (List.length '' {l : List V | legal_dominating_sequence G l})

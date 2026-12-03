import AFTD.Prelude
import AFTD.Kb.Tcs.IsPerfectCode

/-!
# perfect_code_edge_repair_cost

Topic: graphs   Node: 665066df7b68

Provenance: formalization of a published result. Source: arXiv:2611.41121 (Maximum Edge Repair Costs of Perfect Codes in Graphs), Section 1, definition of the single-edge repair cost r(Γ,C;e) = min over D in P(Γ−e) of |C△D|, min ∅ = ∞. The Lean takes any set C and any e : Sym2 V and uses an infimum in ℕ∞ (attained, as ℕ∞ is well-ordered).

Single-edge repair cost r(G, C; e). With V : Type* implicit, takes, in this order, G : SimpleGraph V, C : Set V and e : Sym2 V, and returns a value in ℕ∞: the infimum, over all sets D : Set V that are perfect codes of the graph G.deleteEdges {e} (is_perfect_code (G.deleteEdges {e}) D: every vertex has exactly one vertex of D in its closed neighbourhood), of the extended cardinality (Set.encard) of the symmetric difference symmDiff C D. Written as the doubly indexed infimum ⨅ (D : Set V) (_ : is_perfect_code (G.deleteEdges {e}) D), (symmDiff C D).encard, so it is ⊤ when G.deleteEdges {e} has no perfect code. No hypothesis that C is a perfect code of G or that e is an edge of G is built in.
-/

noncomputable def perfect_code_edge_repair_cost {V : Type*} (G : SimpleGraph V) (C : Set V) (e : Sym2 V) : ℕ∞ :=
  ⨅ (D : Set V) (_ : is_perfect_code (G.deleteEdges {e}) D), (symmDiff C D).encard

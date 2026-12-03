import AFTD.Prelude
import AFTD.Kb.Tcs.PerfectCodeEdgeRepairCost

/-!
# perfect_code_max_edge_repair_cost

Topic: graphs   Node: 57e250a8abbb

Provenance: formalization of a published result. Source: arXiv:2611.41121 (Maximum Edge Repair Costs of Perfect Codes in Graphs), Section 1, definition R(Γ,C) = max over edges e of r(Γ,C;e). The paper assumes E(Γ) ≠ ∅; the Lean supremum is 0 for an edgeless graph.

Maximum edge repair cost R(G, C). With V : Type* implicit, takes, in this order, G : SimpleGraph V and C : Set V, and returns a value in ℕ∞: the supremum over all e : Sym2 V with e ∈ G.edgeSet of perfect_code_edge_repair_cost G C e, written ⨆ (e : Sym2 V) (_ : e ∈ G.edgeSet), perfect_code_edge_repair_cost G C e. It is 0 when G has no edge and ⊤ when deleting some edge leaves no perfect code.
-/

noncomputable def perfect_code_max_edge_repair_cost {V : Type*} (G : SimpleGraph V) (C : Set V) : ℕ∞ :=
  ⨆ (e : Sym2 V) (_ : e ∈ G.edgeSet), perfect_code_edge_repair_cost G C e

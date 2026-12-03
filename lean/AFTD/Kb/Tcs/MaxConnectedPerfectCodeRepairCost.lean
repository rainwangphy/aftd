import AFTD.Prelude
import AFTD.Kb.Tcs.PerfectCodeMaxEdgeRepairCost
import AFTD.Kb.Tcs.IsPerfectCode

/-!
# max_connected_perfect_code_repair_cost

Topic: graphs   Node: 7fa18c5a71f9

Provenance: formalization of a published result. Source: arXiv:2611.41121 (Maximum Edge Repair Costs of Perfect Codes in Graphs), Definition 53: M(n) = max{R(Γ,C) : |V(Γ)| = n, Γ connected, C in P(Γ), R(Γ,C) < ∞}, defined there for n ≥ 2. The Lean is a supremum in ℕ over graphs on Fin n and is also defined (as 0) for n ≤ 1.

The extremal function M(n). Takes n : ℕ and returns a natural number: the supremum (sSup in ℕ) of the set of all k : ℕ for which there exist G : SimpleGraph (Fin n) and C : Set (Fin n) with G.Connected ∧ is_perfect_code G C ∧ perfect_code_max_edge_repair_cost G C = (k : ℕ∞), that is, the largest finite maximum edge repair cost of a perfect code in a connected graph on the vertex set Fin n. (The set is bounded by n; it is empty for n = 0, where the value is 0, and for n = 1 the value is 0.)
-/

noncomputable def max_connected_perfect_code_repair_cost (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (G : SimpleGraph (Fin n)) (C : Set (Fin n)), G.Connected ∧ is_perfect_code G C ∧
    perfect_code_max_edge_repair_cost G C = (k : ℕ∞)}

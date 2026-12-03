import AFTD.Prelude
import AFTD.Kb.Tcs.PerfectCodeMaxEdgeRepairCost
import AFTD.Kb.Tcs.PerfectCodeEdgeRepairCostLeCardSubOne
import AFTD.Kb.Tcs.PerfectCodeEdgeRepairCostLeMax
import AFTD.Kb.Tcs.IsPerfectCode
import AFTD.Kb.Tcs.PerfectCodeEdgeRepairCost

/-!
# perfect_code_max_edge_repair_cost_le_card_sub_one

Topic: graphs   Node: 3c5257f3b1af

Provenance: formalization of a published result. Source: arXiv:2611.41121 (Maximum Edge Repair Costs of Perfect Codes in Graphs), Proposition 9, the part R(Γ,C) ≤ n−1 for finite maximum repair cost (the lower bound 1 ≤ R and the bound 2γ+1 are not included; the Lean does not assume that G has an edge).

Let V be a finite type with at least two elements (2 ≤ Nat.card V), G a graph on V and C a perfect code of G (is_perfect_code G C). If the maximum edge repair cost perfect_code_max_edge_repair_cost G C is not ⊤, then it is at most Nat.card V − 1 (as an element of ℕ∞).
-/

theorem perfect_code_max_edge_repair_cost_le_card_sub_one {V : Type*} [Finite V] (hV : 2 ≤ Nat.card V)
    (G : SimpleGraph V) (C : Set V) (hC : is_perfect_code G C)
    (h : perfect_code_max_edge_repair_cost G C ≠ ⊤) :
    perfect_code_max_edge_repair_cost G C ≤ ((Nat.card V - 1 : ℕ) : ℕ∞) := by
  have hle := fun e he => perfect_code_edge_repair_cost_le_max G C e he
  unfold perfect_code_max_edge_repair_cost
  refine iSup₂_le ?_
  intro e he
  refine perfect_code_edge_repair_cost_le_card_sub_one hV G C hC e he ?_
  intro htop
  exact h (top_le_iff.mp (htop ▸ hle e he))

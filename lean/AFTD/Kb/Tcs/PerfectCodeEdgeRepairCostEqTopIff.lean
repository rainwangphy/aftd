import AFTD.Prelude
import AFTD.Kb.Tcs.PerfectCodeEdgeRepairCost
import AFTD.Kb.Tcs.IsPerfectCode

/-!
# perfect_code_edge_repair_cost_eq_top_iff

Topic: graphs   Node: e4c7f2fe40ed

Provenance: helper lemma. Sanity lemma for the definitions of arXiv:2611.41121 (Maximum Edge Repair Costs of Perfect Codes in Graphs) used to state OP-2848.

For a graph G on a finite type V, a set C and e : Sym2 V, the single-edge repair cost r(G, C; e) is ⊤ if and only if G with e deleted has no perfect code.
-/

theorem perfect_code_edge_repair_cost_eq_top_iff {V : Type*} [Finite V] (G : SimpleGraph V) (C : Set V) (e : Sym2 V) :
    perfect_code_edge_repair_cost G C e = ⊤ ↔ ¬ ∃ D : Set V, is_perfect_code (G.deleteEdges {e}) D := by
  unfold perfect_code_edge_repair_cost
  constructor
  · rintro h ⟨D, hD⟩
    have h1 : (⊤ : ℕ∞) ≤ (symmDiff C D).encard := h ▸ iInf₂_le D hD
    exact (Set.encard_ne_top_iff.mpr (Set.toFinite _)) (top_le_iff.mp h1)
  · intro h
    refine iInf₂_eq_top.mpr ?_
    intro D hD
    exact (h ⟨D, hD⟩).elim

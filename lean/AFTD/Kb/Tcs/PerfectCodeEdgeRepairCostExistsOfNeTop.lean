import AFTD.Prelude
import AFTD.Kb.Tcs.PerfectCodeEdgeRepairCost
import AFTD.Kb.Tcs.IsPerfectCode

/-!
# perfect_code_edge_repair_cost_exists_of_ne_top

Topic: graphs   Node: 678ef98e6147

Provenance: helper lemma. Sanity lemma for the definitions of arXiv:2611.41121 (Maximum Edge Repair Costs of Perfect Codes in Graphs) used to state OP-2848.

For a graph G on V, a set C and e : Sym2 V, if the single-edge repair cost r(G, C; e) is not ⊤ then it is attained: some perfect code D of G with e deleted has r(G, C; e) equal to the extended cardinality of the symmetric difference of C and D.
-/

theorem perfect_code_edge_repair_cost_exists_of_ne_top {V : Type*} (G : SimpleGraph V) (C : Set V) (e : Sym2 V)
    (h : perfect_code_edge_repair_cost G C e ≠ ⊤) :
    ∃ D : Set V, is_perfect_code (G.deleteEdges {e}) D ∧
      perfect_code_edge_repair_cost G C e = (symmDiff C D).encard := by
  unfold perfect_code_edge_repair_cost at h ⊢
  have hne : Nonempty {D : Set V // is_perfect_code (G.deleteEdges {e}) D} := by
    by_contra hcon
    apply h
    refine iInf₂_eq_top.mpr ?_
    intro D hD
    exact (hcon ⟨⟨D, hD⟩⟩).elim
  have hrw : (⨅ (D : Set V) (_ : is_perfect_code (G.deleteEdges {e}) D), (symmDiff C D).encard)
      = ⨅ D : {D : Set V // is_perfect_code (G.deleteEdges {e}) D}, (symmDiff C D.1).encard :=
    (iInf_subtype' (p := fun D : Set V => is_perfect_code (G.deleteEdges {e}) D)
      (f := fun D _ => (symmDiff C D).encard))
  obtain ⟨⟨D, hD⟩, hDeq⟩ := ENat.exists_eq_iInf (fun D : {D : Set V // is_perfect_code (G.deleteEdges {e}) D} => (symmDiff C D.1).encard)
  exact ⟨D, hD, by rw [hrw]; exact hDeq.symm⟩

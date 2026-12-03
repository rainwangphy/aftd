import AFTD.Prelude
import AFTD.Kb.Tcs.PerfectCodeDeleteEdgesNotMemEndpoints
import AFTD.Kb.Tcs.IsPerfectCode

/-!
# repaired_perfect_codes_regular_degree_ge_two

Topic: graphs   Node: 7f580073c062

Provenance: formalization of a published result. Source: arXiv:2611.41121 Theorem 42 -- Maximum Edge Repair Costs of Perfect Codes in Graphs

Let G be a finite simple d-regular graph of degree d ≥ 2 that admits a perfect code, and let u, v be adjacent vertices of G. The set of perfect codes of the graph G with the edge between u and v deleted is equal to the set of perfect codes of G that contain neither u nor v.
-/

/-- For a finite simple d-regular graph of degree d ≥ 2 admitting a perfect code, the perfect codes of G - uv are precisely the perfect codes of G containing neither u nor v. -/
theorem repaired_perfect_codes_regular_degree_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hd : 2 ≤ d) (h_reg : G.IsRegularOfDegree d)
    (h_code : ∃ C : Set V, is_perfect_code G C) (u v : V) (h_edge : G.Adj u v) :
    {D : Set V | is_perfect_code (G.deleteEdges {s(u, v)}) D} =
      {D : Set V | is_perfect_code G D ∧ u ∉ D ∧ v ∉ D} := by
  ext D
  have h_iff (hu : u ∉ D) (hv : v ∉ D) :
      is_perfect_code (G.deleteEdges {s(u, v)}) D ↔ is_perfect_code G D := by
    have h_pred : ∀ x c, (c ∈ D ∧ (c = x ∨ (G.deleteEdges {s(u, v)}).Adj c x)) ↔
        (c ∈ D ∧ (c = x ∨ G.Adj c x)) := by
      intro x c
      by_cases hc : c ∈ D
      · have hcu : c ≠ u := fun h => hu (h ▸ hc)
        have hcv : c ≠ v := fun h => hv (h ▸ hc)
        have hadj : (G.deleteEdges {s(u, v)}).Adj c x ↔ G.Adj c x := by
          rw [SimpleGraph.deleteEdges_adj]
          simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff]
          tauto
        simp only [hc, true_and, hadj]
      · simp only [hc, false_and]
    simp only [is_perfect_code, h_pred]
  constructor
  · intro (hD : is_perfect_code _ D)
    have ⟨hu, hv⟩ := perfect_code_deleteEdges_not_mem_endpoints G d hd h_reg h_code u v h_edge hD
    exact ⟨(h_iff hu hv).mp hD, hu, hv⟩
  · intro ⟨hD, hu, hv⟩
    exact (h_iff hu hv).mpr hD

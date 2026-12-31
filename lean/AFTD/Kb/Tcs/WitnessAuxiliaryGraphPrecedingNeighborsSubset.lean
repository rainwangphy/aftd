import AFTD.Prelude
import AFTD.Kb.Tcs.WitnessAuxiliaryGraph
import AFTD.Kb.Tcs.IsWitnessSystem
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# witness_auxiliary_graph_preceding_neighbors_subset

Topic: graphs   Node: 420e1e7c27a6

Provenance: helper lemma. arXiv:2612.46373 Lemma 4.1 proof

Let G be a finite simple graph equipped with a linear ordering L, let r be a natural number, and let W be a witness system of G with parameter r. For every vertex x, every preceding neighbor of x in the witness auxiliary graph Q_W (a vertex y < x adjacent to x in Q_W) either belongs to SReach_2[G, L, x] \ {x} or belongs to W_z \ {x} for some preceding neighbor z of x in G.
-/

open Classical in
/-- Inclusion of preceding neighbors in the witness auxiliary graph into strong 2-reachability and witness sets. -/
theorem witness_auxiliary_graph_preceding_neighbors_subset
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [LinearOrder V] (r : ℕ) (W : V → Finset V) (hW : is_witness_system G r W) (x : V) :
    Finset.univ.filter (fun y => (witness_auxiliary_graph G W).Adj x y ∧ y < x) ⊆
      (Finset.univ.filter (fun y => y ≤ x ∧ (y = x ∨ G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y ∧ x < z))).erase x ∪
        (Finset.univ.filter (fun z => G.Adj x z ∧ z < x)).biUnion (fun z => (W z).erase x) := by
  intro y hy
  rw [Finset.mem_filter] at hy
  rcases hy with ⟨-, hadj, hyx⟩
  have hne : y ≠ x := ne_of_lt hyx
  have hle : y ≤ x := le_of_lt hyx
  rw [Finset.mem_union]
  have hadj' := hadj.2
  rcases hadj' with hG | ⟨v, hxv, hyv⟩
  · left
    rw [Finset.mem_erase]
    refine ⟨hne, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hle, Or.inr (Or.inl hG)⟩
  · have hx_adj : G.Adj x v := by
      have := hW.1 v hxv
      rw [SimpleGraph.mem_neighborFinset] at this
      exact this.symm
    have hy_adj : G.Adj v y := by
      have := hW.1 v hyv
      rw [SimpleGraph.mem_neighborFinset] at this
      exact this
    have hne_vx : v ≠ x := by
      rintro rfl
      exact G.irrefl hx_adj
    rcases lt_or_gt_of_ne hne_vx with hvx | hxv_lt
    · right
      rw [Finset.mem_biUnion]
      refine ⟨v, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hx_adj, hvx⟩
      · rw [Finset.mem_erase]
        exact ⟨hne, hyv⟩
    · left
      rw [Finset.mem_erase]
      refine ⟨hne, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hle, Or.inr (Or.inr ⟨v, hx_adj, hy_adj, hxv_lt⟩)⟩

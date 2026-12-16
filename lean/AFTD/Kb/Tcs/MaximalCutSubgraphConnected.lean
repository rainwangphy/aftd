import AFTD.Prelude
import AFTD.Kb.Tcs.CutSubgraph
import AFTD.Kb.Tcs.IsInclusionMaximalCut
import AFTD.Kb.Tcs.IsGraphCut
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# maximal_cut_subgraph_connected

Topic: combinatorics   Node: 79f225a33ce6

Provenance: formalization of a published result. Source: arXiv:2612.21463, Lemma 2.1

Let G be a finite connected simple graph on at least 2 vertices. If δ(A) is an inclusion-maximal cut of G, then the cut subgraph (V(G), δ(A)) is connected.
-/

/-- For every inclusion-maximal cut δ(A) of a connected graph on at least 2 vertices, the cut graph (V, δ(A)) is connected. -/
theorem maximal_cut_subgraph_connected
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (A : Set V) (hmax : is_inclusion_maximal_cut G (cut_subgraph G A).edgeSet) :
    (cut_subgraph G A).Connected := by
  open SimpleGraph in
  have : Nonempty V := hconn.nonempty
  refine ⟨fun u v ↦ ?_⟩
  by_contra h_not_reach
  let H := cut_subgraph G A
  let C : Set V := { w | H.Reachable u w }
  have hu : u ∈ C := Reachable.rfl
  have hv : v ∉ C := h_not_reach
  have hC_adj : ∀ x y, H.Adj x y → (x ∈ C ↔ y ∈ C) := by
    intro x y hadj
    dsimp [C]
    exact ⟨fun hx ↦ hx.trans hadj.reachable, fun hy ↦ hy.trans hadj.symm.reachable⟩
  have h_le : H ≤ cut_subgraph G (symmDiff A C) := by
    intro x y hadj
    have hadj_G : G.Adj x y := hadj.1
    have h_cut : (x ∈ A ∧ y ∉ A ∨ x ∉ A ∧ y ∈ A) := hadj.2
    have h_C : (x ∈ C ↔ y ∈ C) := hC_adj x y hadj
    refine ⟨hadj_G, ?_⟩
    simp only [Set.mem_symmDiff]
    tauto
  have h_sub : H.edgeSet ⊆ (cut_subgraph G (symmDiff A C)).edgeSet :=
    edgeSet_subset_edgeSet.mpr h_le
  have h_cut_C' : is_graph_cut G (cut_subgraph G (symmDiff A C)).edgeSet :=
    ⟨symmDiff A C, rfl⟩
  have h_eq : (cut_subgraph G (symmDiff A C)).edgeSet = H.edgeSet :=
    hmax.2 (cut_subgraph G (symmDiff A C)).edgeSet h_cut_C' h_sub
  obtain ⟨p⟩ := hconn u v
  have exists_adj_boundary : ∀ {u' v' : V} (p' : G.Walk u' v'), u' ∈ C → v' ∉ C →
      ∃ x y, x ∈ C ∧ y ∉ C ∧ G.Adj x y := by
    intro u' v' p'
    induction p' with
    | nil => intro hu' hv'; contradiction
    | @cons a b c hadj pw ih =>
      intro ha hc
      by_cases hb : b ∈ C
      · exact ih hb hc
      · exact ⟨a, b, ha, hb, hadj⟩
  obtain ⟨x, y, hx, hy, hadj_G⟩ := exists_adj_boundary p hu hv
  have h_not_H_adj : ¬ H.Adj x y := by
    intro hadj
    have : y ∈ C := (hC_adj x y hadj).mp hx
    exact hy this
  have h_C'_adj : (cut_subgraph G (symmDiff A C)).Adj x y := by
    refine ⟨hadj_G, ?_⟩
    have h_not_cut : ¬ (x ∈ A ∧ y ∉ A ∨ x ∉ A ∧ y ∈ A) := fun h ↦ h_not_H_adj ⟨hadj_G, h⟩
    simp only [Set.mem_symmDiff]
    tauto
  have h_in_C' : s(x, y) ∈ (cut_subgraph G (symmDiff A C)).edgeSet :=
    (cut_subgraph G (symmDiff A C)).mem_edgeSet.mpr h_C'_adj
  rw [h_eq] at h_in_C'
  have h_in_H : H.Adj x y := H.mem_edgeSet.mp h_in_C'
  exact h_not_H_adj h_in_H

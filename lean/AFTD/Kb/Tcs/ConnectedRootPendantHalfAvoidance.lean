import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G

/-!
# connected_root_pendant_half_avoidance

Topic: graphs   Node: 1fe0757ee924

Provenance: helper lemma. Pendant-vertex half-avoidance step toward arXiv:2612.00029, Conjecture 1.

For a finite graph, a degree-one vertex z distinct from root r belongs to at most half of the connected induced sets containing r.
-/

lemma connected_root_pendant_half_avoidance_connected_sdiff_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r z : V}
    (hne : r ≠ z) (hdeg : G.degree z = 1)
    {S : Finset V} (hr : r ∈ S) (hz : z ∈ S) (hconn : (G.induce (S : Set V)).Connected) :
    (G.induce ((S \ {z} : Finset V) : Set V)).Connected := by
  have hdeg' : (G.induce (S : Set V)).degree ⟨z, hz⟩ = 1 := by
    obtain ⟨u, hu1, hu2⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
    have hu_in_S : u ∈ S := by
      have hne_sub : (⟨r, hr⟩ : (S : Set V)) ≠ ⟨z, hz⟩ := by
        intro h
        have : r = z := congrArg Subtype.val h
        exact hne this
      obtain ⟨p⟩ := hconn.preconnected ⟨r, hr⟩ ⟨z, hz⟩
      have hnotnil := p.not_nil_of_ne hne_sub
      have hadj := p.adj_penultimate hnotnil
      rw [SimpleGraph.induce_adj] at hadj
      have hup : p.penultimate.val = u := hu2 p.penultimate.val hadj.symm
      rw [← hup]
      exact p.penultimate.2
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    refine ⟨⟨u, hu_in_S⟩, ?_, ?_⟩
    · exact SimpleGraph.induce_adj.mpr hu1
    · intro ⟨w, hw⟩ hadj
      have : w = u := hu2 w (SimpleGraph.induce_adj.mp hadj)
      ext
      exact this
  have hcompl_conn := hconn.induce_compl_singleton_of_degree_eq_one hdeg'
  let iso : ((G.induce (S : Set V)).induce ({⟨z, hz⟩}ᶜ : Set (S : Set V))) ≃g
      (G.induce ((S \ {z} : Finset V) : Set V)) := {
    toFun := fun ⟨⟨x, hx⟩, hne⟩ => ⟨x, by
      rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_singleton]
      refine ⟨hx, fun hxz => hne ?_⟩
      ext
      exact hxz⟩
    invFun := fun ⟨x, hx⟩ =>
      have hx' : x ∈ S ∧ x ∉ ({z} : Finset V) := by
        rw [Finset.mem_coe, Finset.mem_sdiff] at hx
        exact hx
      ⟨⟨x, hx'.1⟩, by
        intro h
        have : x = z := congrArg Subtype.val h
        rw [Finset.mem_singleton] at hx'
        exact hx'.2 this⟩
    left_inv := by
      intro ⟨⟨x, hx⟩, hne⟩
      rfl
    right_inv := by
      intro ⟨x, hx⟩
      rfl
    map_rel_iff' := by
      intro ⟨⟨x, hx⟩, hxne⟩ ⟨⟨y, hy⟩, hyne⟩
      rfl
  }
  exact iso.connected_iff.mp hcompl_conn

theorem connected_root_pendant_half_avoidance {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r z : V)
    (hne : r ≠ z) (hdeg : G.degree z = 1) :
    2 * connected_vertex_subset_count_through_two G r z ≤
      connected_vertex_subset_count_through G r := by
  classical
  rw [connected_vertex_subset_count_through_two, connected_vertex_subset_count_through]
  let A := Finset.univ.filter (fun S : Finset V => r ∈ S ∧ (G.induce (S : Set V)).Connected)
  let B := Finset.univ.filter (fun S : Finset V => r ∈ S ∧ z ∈ S ∧ (G.induce (S : Set V)).Connected)
  let C := Finset.univ.filter (fun S : Finset V => r ∈ S ∧ z ∉ S ∧ (G.induce (S : Set V)).Connected)
  have hB_le_C : B.card ≤ C.card := by
    apply Finset.card_le_card_of_injOn (fun S => S \ {z})
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_filter] at hS ⊢
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · rw [Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨hS.2.1, hne⟩
      · intro hz_in
        exact (Finset.mem_sdiff.mp hz_in).2 (Finset.mem_singleton_self z)
      · exact connected_root_pendant_half_avoidance_connected_sdiff_singleton G hne hdeg hS.2.1 hS.2.2.1 hS.2.2.2
    · intro S₁ hS₁ S₂ hS₂ heq
      dsimp at heq
      rw [Finset.mem_coe, Finset.mem_filter] at hS₁ hS₂
      have h1 : S₁ = (S₁ \ {z}) ∪ {z} := by
        rw [Finset.sdiff_union_of_subset]
        simpa using hS₁.2.2.1
      have h2 : S₂ = (S₂ \ {z}) ∪ {z} := by
        rw [Finset.sdiff_union_of_subset]
        simpa using hS₂.2.2.1
      rw [h1, h2, heq]
  have hdisj : Disjoint B C := by
    rw [Finset.disjoint_filter]
    intro S _ hB hC
    exact hC.2.1 hB.2.1
  have hBC_le_A : B.card + C.card ≤ A.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    apply Finset.card_le_card
    intro S hS
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hS
    rw [Finset.mem_filter]
    cases hS with
    | inl h => exact ⟨h.1, h.2.1, h.2.2.2⟩
    | inr h => exact ⟨h.1, h.2.1, h.2.2.2⟩
  linarith

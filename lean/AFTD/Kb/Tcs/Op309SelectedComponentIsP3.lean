import AFTD.Prelude
import AFTD.Kb.Tcs.Op309SelectedEdgeGraph

/-!
# op309_selected_component_is_p3

Topic: graphs   Node: 2fe2b9d013d1

Provenance: helper lemma. Helper for op309_acyclic_leaf_interaction_acyclic_source (OP-309 almost-star port route): under its three degree hypotheses on the selected edge set R, every selected component is a P3.

Let R be a finite set of edges of a simple graph G such that every vertex lies on at most two edges of R, every edge of R is line-graph-adjacent to another edge of R, and no edge of R joins two vertices each on two edges of R. Then for every vertex a on an edge of R there are distinct u, v, w with s(u,v), s(v,w) in R, with u and w on exactly one edge of R and v on exactly two, such that every vertex reachable from a in op309_selected_edge_graph G R is u, v or w.
-/

theorem op309_selected_component_is_p3
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) (R : Finset G.edgeSet)
    (hd : ∀ v : V, (R.filter fun e => v ∈ e.1).card ≤ 2)
    (hiso : ∀ e ∈ R, ∃ f ∈ R, G.lineGraph.Adj e f)
    (h22 : ∀ e ∈ R, ¬ ∃ a b : V, e.1 = s(a,b) ∧ (R.filter fun e => a ∈ e.1).card = 2 ∧
      (R.filter fun e => b ∈ e.1).card = 2)
    (a : V) (ha : (R.filter fun g => a ∈ g.1).Nonempty) :
    ∃ u v w : V, [u,v,w].Nodup ∧ s(u,v) ∈ R.image Subtype.val ∧ s(v,w) ∈ R.image Subtype.val ∧
      (R.filter fun e => u ∈ e.1).card = 1 ∧ (R.filter fun e => v ∈ e.1).card = 2 ∧
      (R.filter fun e => w ∈ e.1).card = 1 ∧
      ∀ b : V, (op309_selected_edge_graph G R).Reachable a b → b = u ∨ b = v ∨ b = w := by
  classical
  obtain ⟨e, he⟩ := ha
  rw [Finset.mem_filter] at he
  obtain ⟨heR, hae⟩ := he
  obtain ⟨f, hfR, hadj⟩ := hiso e heR
  rw [SimpleGraph.lineGraph_adj_iff_exists] at hadj
  obtain ⟨hne, v, hve, hvf⟩ := hadj
  obtain ⟨u, hu⟩ : ∃ u, e.1 = s(v,u) := ⟨Sym2.Mem.other hve, (Sym2.other_spec hve).symm⟩
  obtain ⟨w, hw⟩ : ∃ w, f.1 = s(v,w) := ⟨Sym2.Mem.other hvf, (Sym2.other_spec hvf).symm⟩
  have huv : u ≠ v := by
    intro h
    have := G.not_isDiag_of_mem_edgeSet e.2
    rw [hu, h] at this
    exact this rfl
  have hwv : w ≠ v := by
    intro h
    have := G.not_isDiag_of_mem_edgeSet f.2
    rw [hw, h] at this
    exact this rfl
  have huw : u ≠ w := by
    intro h; apply hne; apply Subtype.ext; rw [hu, hw, h]
  have hsub : ({e, f} : Finset G.edgeSet) ⊆ R.filter (fun e => v ∈ e.1) := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter]
    rcases hx with rfl | rfl
    · exact ⟨heR, hve⟩
    · exact ⟨hfR, hvf⟩
  have hcv : (R.filter fun e => v ∈ e.1).card = 2 :=
    le_antisymm (hd v) (by rw [← Finset.card_pair hne]; exact Finset.card_le_card hsub)
  have F1 : ∀ g ∈ R, v ∈ g.1 → g = e ∨ g = f := by
    intro g hg hvg
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; exact hd v)
    have : g ∈ ({e, f} : Finset G.edgeSet) := by
      rw [heq, Finset.mem_filter]; exact ⟨hg, hvg⟩
    rwa [Finset.mem_insert, Finset.mem_singleton] at this
  have hue : u ∈ e.1 := by rw [hu]; exact Sym2.mem_mk_right _ _
  have hwf : w ∈ f.1 := by rw [hw]; exact Sym2.mem_mk_right _ _
  have hcu : (R.filter fun e => u ∈ e.1).card = 1 := by
    have h1 : 0 < (R.filter fun e => u ∈ e.1).card :=
      Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨heR, hue⟩⟩
    have h2 : (R.filter fun e => u ∈ e.1).card ≠ 2 := fun h => h22 e heR ⟨v, u, hu, hcv, h⟩
    have := hd u
    omega
  have hcw : (R.filter fun e => w ∈ e.1).card = 1 := by
    have h1 : 0 < (R.filter fun e => w ∈ e.1).card :=
      Finset.card_pos.2 ⟨f, Finset.mem_filter.2 ⟨hfR, hwf⟩⟩
    have h2 : (R.filter fun e => w ∈ e.1).card ≠ 2 := fun h => h22 f hfR ⟨v, w, hw, hcv, h⟩
    have := hd w
    omega
  have F2 : ∀ g ∈ R, u ∈ g.1 → g = e := by
    intro g hg hug
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hcu
    have h1 : e ∈ R.filter (fun e => u ∈ e.1) := Finset.mem_filter.2 ⟨heR, hue⟩
    have h2 : g ∈ R.filter (fun e => u ∈ e.1) := Finset.mem_filter.2 ⟨hg, hug⟩
    rw [hz, Finset.mem_singleton] at h1 h2
    rw [h1, h2]
  have F3 : ∀ g ∈ R, w ∈ g.1 → g = f := by
    intro g hg hwg
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hcw
    have h1 : f ∈ R.filter (fun e => w ∈ e.1) := Finset.mem_filter.2 ⟨hfR, hwf⟩
    have h2 : g ∈ R.filter (fun e => w ∈ e.1) := Finset.mem_filter.2 ⟨hg, hwg⟩
    rw [hz, Finset.mem_singleton] at h1 h2
    rw [h1, h2]
  have hcl : ∀ p p' : V, (p = u ∨ p = v ∨ p = w) → (op309_selected_edge_graph G R).Adj p p' →
      (p' = u ∨ p' = v ∨ p' = w) := by
    intro p p' hp hadj
    rw [op309_selected_edge_graph, SimpleGraph.fromEdgeSet_adj] at hadj
    obtain ⟨hmem, -⟩ := hadj
    rw [Finset.mem_coe, Finset.mem_image] at hmem
    obtain ⟨g, hg, hgp⟩ := hmem
    have hpg : p ∈ g.1 := by rw [hgp]; exact Sym2.mem_mk_left _ _
    have hp'g : p' ∈ g.1 := by rw [hgp]; exact Sym2.mem_mk_right _ _
    have hge : g = e ∨ g = f := by
      rcases hp with rfl | rfl | rfl
      · exact Or.inl (F2 g hg hpg)
      · exact F1 g hg hpg
      · exact Or.inr (F3 g hg hpg)
    rcases hge with rfl | rfl
    · rw [hu, Sym2.mem_iff] at hp'g; tauto
    · rw [hw, Sym2.mem_iff] at hp'g; tauto
  have hwalk : ∀ x y : V, (op309_selected_edge_graph G R).Walk x y →
      (x = u ∨ x = v ∨ x = w) → (y = u ∨ y = v ∨ y = w) := by
    intro x y p
    induction p with
    | nil => exact id
    | cons h p ih => exact fun hx => ih (hcl _ _ hx h)
  refine ⟨u, v, w, ?_, ?_, ?_, hcu, hcv, hcw, ?_⟩
  · simp [huv, huw, hwv.symm]
  · rw [Finset.mem_image]; exact ⟨e, heR, by rw [hu]; exact Sym2.eq_swap⟩
  · rw [Finset.mem_image]; exact ⟨f, hfR, hw⟩
  · intro b hb
    obtain ⟨p⟩ := hb
    apply hwalk a b p
    rw [hu, Sym2.mem_iff] at hae; tauto

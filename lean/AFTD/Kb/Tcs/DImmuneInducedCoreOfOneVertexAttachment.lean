import AFTD.Prelude
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.GraphHasDCut

/-!
# d_immune_induced_core_of_one_vertex_attachment

Topic: graphs   Node: 11a27e44ffb9

Provenance: helper lemma.

If a graph is d-immune and every edge from outside an induced core meets that core at one fixed vertex, then the induced core is d-immune.
-/

open scoped Classical in
lemma d_immune_induced_core_of_one_vertex_attachment_inter_map
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V)
    (B : Finset (S : Set V)) (w : (S : Set V)) :
    let emb : (S : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    G.neighborFinset (emb w) ∩ B.map emb =
        ((G.induce (S : Set V)).neighborFinset w ∩ B).map emb := by
  intro emb
  ext x
  simp only [emb, Finset.mem_map, Finset.mem_inter,
    SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj, Function.Embedding.coeFn_mk,
    Subtype.exists]
  constructor
  · rintro ⟨hadj, a, haS, haB, rfl⟩
    exact ⟨a, haS, ⟨hadj, haB⟩, rfl⟩
  · rintro ⟨a, haS, ⟨hadj, haB⟩, rfl⟩
    exact ⟨hadj, a, haS, haB, rfl⟩

open scoped Classical in
lemma d_immune_induced_core_of_one_vertex_attachment_cut_compl
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) (A : Finset V) (h : graph_is_d_cut G d A) :
    graph_is_d_cut G d Aᶜ := by
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨h2, ?_, ?_, ?_⟩
  · rwa [compl_compl]
  · intro u hu
    rw [sdiff_compl]
    exact h4 u hu
  · intro v hv
    rw [compl_compl] at hv
    rw [← Finset.sdiff_eq_inter_compl]
    exact h3 v hv

open scoped Classical in
lemma d_immune_induced_core_of_one_vertex_attachment_cut_of_core_cut
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) (S : Finset V) (z : V) (zs : z ∈ S)
    (attach : ∀ u v, u ∉ S → v ∈ S → G.Adj u v → v = z)
    (A' : Finset (S : Set V)) (hA' : graph_is_d_cut (G.induce (S : Set V)) d A')
    (hz : (⟨z, zs⟩ : (S : Set V)) ∈ A') :
    graph_has_d_cut G d := by
  let emb : (S : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let A : Finset V := A'.map emb ∪ Sᶜ
  have hAc : Aᶜ = (A'ᶜ).map emb := by
    ext x; simp [A, emb]; tauto
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · exact ⟨z, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨z, zs⟩, hz, rfl⟩)⟩
  · obtain ⟨w, hw⟩ := hA'.2.1
    rw [hAc]
    exact ⟨w.1, Finset.mem_map.mpr ⟨w, hw, rfl⟩⟩
  · intro u hu
    rw [Finset.sdiff_eq_inter_compl, hAc]
    rcases Finset.mem_union.mp hu with huA' | huSc
    · obtain ⟨u0, hu0, rfl⟩ := Finset.mem_map.mp huA'
      rw [d_immune_induced_core_of_one_vertex_attachment_inter_map G S A'ᶜ u0,
        Finset.card_map, ← Finset.sdiff_eq_inter_compl]
      exact hA'.2.2.1 u0 hu0
    · rw [Finset.mem_compl] at huSc
      have hempty : G.neighborFinset u ∩ (A'ᶜ).map emb = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_map] at hx
        rcases hx with ⟨hadj, ⟨⟨w, hwS⟩, hwcompl, rfl⟩⟩
        have hz_eq : w = z := attach u w huSc hwS hadj
        have : (⟨w, hwS⟩ : (S : Set V)) = ⟨z, zs⟩ := Subtype.ext hz_eq
        rw [this] at hwcompl
        exact Finset.mem_compl.mp hwcompl hz
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le d
  · intro v hv
    have hv' : v ∈ (A'ᶜ).map emb := by rwa [← hAc]
    obtain ⟨v0, hv0, rfl⟩ := Finset.mem_map.mp hv'
    have hempty : G.neighborFinset (emb v0) ∩ Sᶜ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_compl] at hx
      have hadj : G.Adj x (emb v0) := hx.1.symm
      have hvz : (emb v0 : V) = z := attach x (emb v0) hx.2 v0.2 hadj
      have : v0 = ⟨z, zs⟩ := Subtype.ext hvz
      rw [this] at hv0
      exact Finset.mem_compl.mp hv0 hz
    have hinter : G.neighborFinset (emb v0) ∩ A = G.neighborFinset (emb v0) ∩ A'.map emb := by
      calc G.neighborFinset (emb v0) ∩ A
        _ = (G.neighborFinset (emb v0) ∩ A'.map emb) ∪ (G.neighborFinset (emb v0) ∩ Sᶜ) := by
          dsimp [A]; rw [Finset.inter_union_distrib_left]
        _ = (G.neighborFinset (emb v0) ∩ A'.map emb) ∪ ∅ := by rw [hempty]
        _ = G.neighborFinset (emb v0) ∩ A'.map emb := Finset.union_empty _
    rw [hinter, d_immune_induced_core_of_one_vertex_attachment_inter_map G S A' v0,
      Finset.card_map]
    exact hA'.2.2.2 v0 hv0

open scoped Classical in
theorem d_immune_induced_core_of_one_vertex_attachment {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (S : Finset V) (z : V) (zs : z ∈ S) (attach : ∀ u v, u ∉ S → v ∈ S → G.Adj u v → v = z) (imm : graph_is_d_immune G d) : graph_is_d_immune (G.induce (S : Set V)) d := by
  intro hcut
  rcases hcut with ⟨A', hA'⟩
  by_cases hz : (⟨z, zs⟩ : (S : Set V)) ∈ A'
  · exact imm (d_immune_induced_core_of_one_vertex_attachment_cut_of_core_cut
      G d S z zs attach A' hA' hz)
  · have hz' : (⟨z, zs⟩ : (S : Set V)) ∈ A'ᶜ := Finset.mem_compl.mpr hz
    have hA'c : graph_is_d_cut (G.induce (S : Set V)) d A'ᶜ :=
      d_immune_induced_core_of_one_vertex_attachment_cut_compl _ _ _ hA'
    exact imm (d_immune_induced_core_of_one_vertex_attachment_cut_of_core_cut
      G d S z zs attach A'ᶜ hA'c hz')

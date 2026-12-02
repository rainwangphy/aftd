import AFTD.Prelude
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.GraphHasDCut

/-!
# two_root_cheap_balanced_split_implies_source_bound_for_adjacent_dominating_pair

Topic: graphs   Node: c2b948dfbbee

Provenance: helper lemma. Original step toward OP-2092, Question 1 of arXiv:2611.26556.

If the price-eight balanced split assertion holds for every rooted graph, then every finite simple 2-immune graph on at least five vertices with two adjacent vertices dominating all other noncubic vertices satisfies 7m ≥ 15(n−1).
-/

open scoped Classical in
theorem two_root_cheap_balanced_split_implies_source_bound_for_adjacent_dominating_pair
    (split : ∀ {V : Type} [Fintype V] [DecidableEq V], ∀ (G : SimpleGraph V) (a b : V), a≠b → ¬G.Adj a b →
      5≤Fintype.card V → (∀ v, v≠a → v≠b → 3≤G.degree v) →
      (∀ v, v≠a → v≠b → G.degree v≠3 → G.Adj v a ∨ G.Adj v b) →
      (∀ T : Finset V, a∉T → b∉T → ¬graph_is_d_cut G 2 T) →
      7*G.edgeFinset.card < 15*(Fintype.card V-2)+8 →
      ∃ T : Finset V, a∈T ∧ b∉T ∧ graph_is_d_cut G 2 T ∧
        (G.neighborFinset a \ T).card ≤ 1 ∧ (G.neighborFinset b ∩ T).card ≤ 1)
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (order : 5≤Fintype.card V)
    (a b : V) (edge : G.Adj a b)
    (dom : ∀ v, v≠a → v≠b → G.degree v≠3 → G.Adj v a ∨ G.Adj v b) :
    15*(Fintype.card V-1) ≤ 7*G.edgeFinset.card := by
  classical
  have hab : a ≠ b := G.ne_of_adj edge
  have min_deg : ∀ v : V, 3 ≤ G.degree v := by
    intro v
    by_contra hv
    have hle : G.degree v ≤ 2 := by omega
    have hcut : graph_is_d_cut G 2 {v} := by
      unfold graph_is_d_cut
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact Finset.singleton_nonempty v
      · have h2 : 1 < Fintype.card V := by omega
        obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card h2 v
        exact ⟨w, by simp [hw]⟩
      · intro u hu
        simp only [Finset.mem_singleton] at hu
        subst u
        calc (G.neighborFinset v \ {v}).card ≤ (G.neighborFinset v).card :=
              Finset.card_le_card Finset.sdiff_subset
          _ = G.degree v := rfl
          _ ≤ 2 := hle
      · intro w hw
        calc (G.neighborFinset w ∩ {v}).card ≤ ({v} : Finset V).card :=
              Finset.card_le_card Finset.inter_subset_right
          _ = 1 := Finset.card_singleton v
          _ ≤ 2 := by omega
    exact imm ⟨{v}, hcut⟩
  by_contra hgoal
  push_neg at hgoal
  let H : SimpleGraph V := G.deleteEdges (↑({s(a,b)} : Finset (Sym2 V)))
  letI : DecidableRel H.Adj := fun x y => Classical.propDecidable (H.Adj x y)
  have hsym_u : ∀ u w : V, s(u,w) = s(a,b) → (u = a ∨ u = b) := by
    intro u w h
    have hmem : u ∈ s(a,b) := by rw [← h]; simp
    simpa [Sym2.mem_iff] using hmem
  have hsym_w : ∀ u w : V, s(u,w) = s(a,b) → (w = a ∨ w = b) := by
    intro u w h
    have hmem : w ∈ s(a,b) := by rw [← h]; simp
    simpa [Sym2.mem_iff] using hmem
  have hHadj : ∀ u w : V, (H.Adj u w ↔ G.Adj u w ∧ s(u,w) ≠ s(a,b)) := by
    intro u w
    show ((G.deleteEdges (↑({s(a,b)} : Finset (Sym2 V)))).Adj u w
      ↔ G.Adj u w ∧ s(u,w) ≠ s(a,b))
    rw [SimpleGraph.deleteEdges_adj, Finset.mem_coe, Finset.mem_singleton]
  have hnotadj : ¬ H.Adj a b := by
    intro h
    exact ((hHadj a b).mp h).2 rfl
  have hne_s : ∀ w u : V, w ≠ a → w ≠ b → s(w,u) ≠ s(a,b) := by
    intro w u hwa hwb hc
    rcases hsym_u w u hc with h1 | h1
    · exact hwa h1
    · exact hwb h1
  have hne_s' : ∀ u w : V, w ≠ a → w ≠ b → s(u,w) ≠ s(a,b) := by
    intro u w hwa hwb hc
    rcases hsym_w u w hc with h1 | h1
    · exact hwa h1
    · exact hwb h1
  have hHneigh : ∀ u : V, u ≠ a → u ≠ b → H.neighborFinset u = G.neighborFinset u := by
    intro u hua hub
    ext w
    simp only [SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => ((hHadj u w).mp h).1, fun h => (hHadj u w).mpr ⟨h, hne_s u w hua hub⟩⟩
  have hHdegree : ∀ u : V, u ≠ a → u ≠ b → H.degree u = G.degree u := by
    intro u hua hub
    exact congrArg Finset.card (hHneigh u hua hub)
  have hHinter : ∀ (T : Finset V), a ∉ T → b ∉ T → ∀ v : V,
      (H.neighborFinset v ∩ T = G.neighborFinset v ∩ T) := by
    intro T ha hb v
    ext w
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨h, hw⟩
      exact ⟨((hHadj v w).mp h).1, hw⟩
    · rintro ⟨h, hw⟩
      refine ⟨(hHadj v w).mpr ⟨h, hne_s' v w ?_ ?_⟩, hw⟩
      · intro h1; exact ha (h1 ▸ hw)
      · intro h1; exact hb (h1 ▸ hw)
  have hmemG : s(a,b) ∈ G.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact edge
  have hHcard : H.edgeFinset.card ≤ G.edgeFinset.card - 1 := by
    have hsub : H.edgeFinset ⊆ G.edgeFinset.erase s(a,b) := by
      intro x hx
      rw [SimpleGraph.mem_edgeFinset] at hx
      induction x using Sym2.ind with
      | _ u w =>
        rw [SimpleGraph.mem_edgeSet] at hx
        rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact ⟨((hHadj u w).mp hx).2, ((hHadj u w).mp hx).1⟩
    calc H.edgeFinset.card ≤ (G.edgeFinset.erase s(a,b)).card := Finset.card_le_card hsub
      _ = G.edgeFinset.card - 1 := Finset.card_erase_of_mem hmemG
  have hdeg' : ∀ v : V, v ≠ a → v ≠ b → 3 ≤ H.degree v := by
    intro v hva hvb
    rw [hHdegree v hva hvb]
    exact min_deg v
  have hdom' : ∀ v : V, v ≠ a → v ≠ b → (H.degree v ≠ 3 → (H.Adj v a ∨ H.Adj v b)) := by
    intro v hva hvb hd
    have hdG : G.degree v ≠ 3 := by rw [← hHdegree v hva hvb]; exact hd
    rcases dom v hva hvb hdG with h | h
    · exact Or.inl ((hHadj v a).mpr ⟨h, hne_s v a hva hvb⟩)
    · exact Or.inr ((hHadj v b).mpr ⟨h, hne_s v b hva hvb⟩)
  have himm' : ∀ T : Finset V, a ∉ T → b ∉ T → ¬ graph_is_d_cut H 2 T := by
    intro T ha hb hcut
    apply imm
    obtain ⟨hneT, hcoT, houtT, hinT⟩ := hcut
    refine ⟨T, hneT, hcoT, ?_, ?_⟩
    · intro u hu
      have hua : u ≠ a := fun h => ha (h ▸ hu)
      have hub : u ≠ b := fun h => hb (h ▸ hu)
      rw [← hHneigh u hua hub]
      exact houtT u hu
    · intro v hv
      rw [← hHinter T ha hb v]
      exact hinT v hv
  have hsmall : 7 * H.edgeFinset.card < 15 * (Fintype.card V - 2) + 8 := by
    have hpos : 0 < G.edgeFinset.card := Finset.card_pos.mpr ⟨s(a,b), hmemG⟩
    omega
  obtain ⟨T, hTa, hTb, hcutT, hcheapA, hcheapB⟩ :=
    split (G := H) (a := a) (b := b) hab hnotadj order hdeg' hdom' himm' hsmall
  obtain ⟨_, _, houtT, hinT⟩ := hcutT
  refine imm ⟨T, ⟨a, hTa⟩, ⟨b, by simp [hTb]⟩, ?_, ?_⟩
  · intro u hu
    by_cases hua : u = a
    · have huaT : a ∈ T := hua ▸ hu
      rw [hua]
      have hsub : G.neighborFinset a \ T ⊆ (H.neighborFinset a \ T) ∪ {b} := by
        intro w hw
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
        obtain ⟨hadj, hwT⟩ := hw
        rw [Finset.mem_union, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
          Finset.mem_singleton]
        by_cases hwb : w = b
        · exact Or.inr hwb
        · exact Or.inl ⟨(hHadj a w).mpr ⟨hadj, hne_s' a w (fun h1 => hwT (h1 ▸ huaT)) hwb⟩, hwT⟩
      calc (G.neighborFinset a \ T).card
          ≤ ((H.neighborFinset a \ T) ∪ {b}).card := Finset.card_le_card hsub
        _ ≤ (H.neighborFinset a \ T).card + ({b} : Finset V).card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := by
            rw [Finset.card_singleton]
            exact Nat.add_le_add_right hcheapA 1
        _ = 2 := rfl
    · have hub : u ≠ b := fun h => hTb (h ▸ hu)
      rw [← hHneigh u hua hub]
      exact houtT u hu
  · intro v hv
    have hvT : v ∉ T := by simpa using hv
    by_cases hvb : v = b
    · rw [hvb]
      have hsub : G.neighborFinset b ∩ T ⊆ (H.neighborFinset b ∩ T) ∪ {a} := by
        intro w hw
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
        obtain ⟨hadj, hwT⟩ := hw
        rw [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          Finset.mem_singleton]
        by_cases hwa : w = a
        · exact Or.inr hwa
        · exact Or.inl ⟨(hHadj b w).mpr
            ⟨hadj, hne_s' b w hwa (fun h1 => (G.ne_of_adj hadj) h1.symm)⟩, hwT⟩
      calc (G.neighborFinset b ∩ T).card
          ≤ ((H.neighborFinset b ∩ T) ∪ {a}).card := Finset.card_le_card hsub
        _ ≤ (H.neighborFinset b ∩ T).card + ({a} : Finset V).card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := by
            rw [Finset.card_singleton]
            exact Nat.add_le_add_right hcheapB 1
        _ = 2 := rfl
    · have hva : v ≠ a := fun h => hvT (h ▸ hTa)
      rw [← hHneigh v hva hvb]
      exact hinT v hv

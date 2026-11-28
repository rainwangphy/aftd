import AFTD.Prelude
import AFTD.Kb.Tcs.Op309SelectedEdgeGraph

/-!
# op309_p3_forest_selected_edge_count

Topic: graphs   Node: 731d0ace8d9a

Provenance: helper lemma. P3-forest edge count needed for the cubic equality boundary in OP-309.

A selected-edge graph of maximum degree two, with no selected edge joining two degree-two vertices and no isolated selected edge, has three covered vertices per two selected edges.
-/

open scoped BigOperators

private theorem in1254_degree_one_two_edge_count
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hbound : ∀ v, H.degree v ≤ 2)
    (hdifferent : ∀ a b, H.Adj a b → H.degree a ≠ H.degree b) :
    3 * H.edgeFinset.card + 2 * ((Finset.univ : Finset V).filter
      fun v => H.degree v = 0).card = 2 * Fintype.card V := by
  classical
  let C : Finset V := Finset.univ.filter fun v => H.degree v = 2
  let L : Finset V := Finset.univ.filter fun v => H.degree v = 1
  let U : Finset V := Finset.univ.filter fun v => H.degree v = 0
  have hdis : Disjoint C L := by
    apply Finset.disjoint_left.mpr
    intro v hvC hvL
    have hc := (Finset.mem_filter.mp hvC).2
    have hl := (Finset.mem_filter.mp hvL).2
    omega
  have hbip : H.IsBipartiteWith (C : Set V) (L : Set V) := by
    refine ⟨Finset.disjoint_coe.mpr hdis, ?_⟩
    intro a b hab
    have ha := hab.degree_pos_left
    have hb := hab.degree_pos_right
    have hba := hbound a
    have hbb := hbound b
    have hne := hdifferent a b hab
    simp only [Finset.mem_coe, C, L, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hsumC : ∑ v ∈ C, H.degree v = 2 * C.card := by
    calc
      _ = ∑ _v ∈ C, 2 := Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)
      _ = _ := by simp [Nat.mul_comm]
  have hsumL : ∑ v ∈ L, H.degree v = L.card := by
    calc
      _ = ∑ _v ∈ L, 1 := Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)
      _ = _ := by simp
  have hedgesC : 2 * C.card = H.edgeFinset.card := by
    rw [← hsumC]
    exact H.isBipartiteWith_sum_degrees_eq_card_edges hbip
  have hedgesL : L.card = H.edgeFinset.card := by
    rw [← hsumL]
    exact H.isBipartiteWith_sum_degrees_eq_card_edges' hbip
  have hpartition : C ∪ L = Uᶜ := by
    ext v
    have h := hbound v
    simp only [Finset.mem_union, Finset.mem_compl, C, L, U, Finset.mem_filter,
      Finset.mem_univ, true_and]
    omega
  have hcard : C.card + L.card + U.card = Fintype.card V := by
    have hc := Finset.card_union_of_disjoint hdis
    rw [hpartition, Finset.card_compl] at hc
    have hu := Finset.card_le_univ U
    omega
  change 3 * H.edgeFinset.card + 2 * U.card = 2 * Fintype.card V
  omega

theorem op309_p3_forest_selected_edge_count
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset G.edgeSet)
    (hbound : ∀ v, (R.filter fun e => v ∈ e.1).card ≤ 2)
    (hpaths : ∀ e ∈ R, ¬ ∃ a b : V, e.1 = s(a,b) ∧
      (R.filter fun f => a ∈ f.1).card = 2 ∧
      (R.filter fun f => b ∈ f.1).card = 2)
    (hneighbors : ∀ e ∈ R, ∃ f ∈ R, G.lineGraph.Adj e f) :
    3 * R.card + 2 * ((Finset.univ : Finset V).filter
      fun v => (R.filter fun e => v ∈ e.1).card = 0).card = 2 * Fintype.card V := by
  classical
  let H := op309_selected_edge_graph G R
  letI : DecidableRel H.Adj := Classical.decRel _
  have hedges : H.edgeFinset = R.image Subtype.val := by
    ext e
    rw [SimpleGraph.mem_edgeFinset]
    change e ∈ (SimpleGraph.fromEdgeSet (↑(R.image Subtype.val) : Set (Sym2 V))).edgeSet ↔ _
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    constructor
    · intro he
      exact he.1
    · intro he
      obtain ⟨f,hf,hfe⟩ := Finset.mem_image.mp he
      refine ⟨he, ?_⟩
      have hnot := G.not_isDiag_of_mem_edgeSet f.2
      simpa [Sym2.mem_diagSet, ← hfe] using hnot
  have hdegree : ∀ v, H.degree v = (R.filter fun e => v ∈ e.1).card := by
    intro v
    rw [← H.card_incidenceFinset_eq_degree v, H.incidenceFinset_eq_filter, hedges,
      Finset.filter_image]
    exact Finset.card_image_iff.mpr (fun _ _ _ _ h => Subtype.ext h)
  have hHbound : ∀ v, H.degree v ≤ 2 := by intro v; rw [hdegree]; exact hbound v
  have hdiff : ∀ a b, H.Adj a b → H.degree a ≠ H.degree b := by
    intro a b hab heq
    have hposA := hab.degree_pos_left
    have hposB := hab.degree_pos_right
    have hbA := hHbound a
    have hbB := hHbound b
    have hp : s(a,b) ∈ R.image Subtype.val := by
      exact ((SimpleGraph.fromEdgeSet_adj (↑(R.image Subtype.val) : Set (Sym2 V))).mp hab).1
    obtain ⟨e,he,heval⟩ := Finset.mem_image.mp hp
    by_cases htwo : H.degree a = 2
    · apply hpaths e he
      exact ⟨a,b,heval, by simpa [hdegree] using htwo,
        by rw [← hdegree b, ← heq]; exact htwo⟩
    · have ha : (R.filter fun f => a ∈ f.1).card = 1 := by rw [← hdegree]; omega
      have hb : (R.filter fun f => b ∈ f.1).card = 1 := by rw [← hdegree]; omega
      obtain ⟨f,hf,hef⟩ := hneighbors e he
      obtain ⟨hne,w,hwe,hwf⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hef
      have hw : w = a ∨ w = b := by rw [heval, Sym2.mem_iff] at hwe; exact hwe
      rcases hw with hwa | hwb
      · subst w
        have hle : (R.filter fun f => a ∈ f.1).card ≤ 1 := by omega
        have he' : e ∈ R.filter (fun f => a ∈ f.1) := by
          simp [he,heval]
        have hf' : f ∈ R.filter (fun f => a ∈ f.1) := by simp [hf,hwf]
        exact hne ((Finset.card_le_one.mp hle) e he' f hf')
      · subst w
        have hle : (R.filter fun f => b ∈ f.1).card ≤ 1 := by omega
        have he' : e ∈ R.filter (fun f => b ∈ f.1) := by
          simp [he,heval]
        have hf' : f ∈ R.filter (fun f => b ∈ f.1) := by simp [hf,hwf]
        exact hne ((Finset.card_le_one.mp hle) e he' f hf')
  have hc : H.edgeFinset.card = R.card := by
    rw [hedges]
    exact Finset.card_image_iff.mpr (fun _ _ _ _ h => Subtype.ext h)
  have hu : ((Finset.univ : Finset V).filter fun v => H.degree v = 0) =
      ((Finset.univ : Finset V).filter fun v => (R.filter fun e => v ∈ e.1).card = 0) := by
    ext v
    simp [hdegree]
  simpa only [hc,hu] using in1254_degree_one_two_edge_count H hHbound hdiff

import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsAnchorFree
import AFTD.Kb.Tcs.SimpleGraphIsVertexInducedCovered
import AFTD.Kb.Tcs.G

/-!
# simple_graph_is_vertex_induced_covered_of_anchor_free

Topic: graphs   Node: bcba3709f77a

Provenance: helper lemma. arXiv:2611.32711, Lemma 3.10

If a finite simple graph G is anchor-free, then for every non-empty vertex subset s (with 0 < s.card), G is vertex induced G[s]-covered.
-/

private lemma simple_graph_is_vertex_induced_covered_of_anchor_free_transport {V : Type*} [Fintype V]
    {G : SimpleGraph V} {a b : Finset V} (e : G.induce (a : Set V) ≃g G.induce (b : Set V))
    (s' : Finset V) (hs' : (s' : Set V) ⊆ (a : Set V)) :
    ∃ t : Finset V, (t : Set V) ⊆ (b : Set V) ∧
      Nonempty (G.induce (s' : Set V) ≃g G.induce (t : Set V)) ∧
      ∀ x (hx : x ∈ s'), (e ⟨x, hs' hx⟩ : ↥(b : Set V)).1 ∈ t := by
  classical
  set f : V → V := fun x => if h : x ∈ (a : Set V) then (e ⟨x, h⟩ : ↥(b : Set V)).1 else x with hf
  have hf_apply : ∀ x (hx : x ∈ s'), f x = (e ⟨x, hs' hx⟩ : ↥(b : Set V)).1 := by
    intro x hx
    simp only [hf]
    rw [dif_pos (hs' hx)]
  have hinj : Set.InjOn f (s' : Set V) := by
    intro x hx y hy hxy
    rw [hf_apply x hx, hf_apply y hy] at hxy
    have h1 : e ⟨x, hs' hx⟩ = e ⟨y, hs' hy⟩ := Subtype.ext hxy
    have h2 : (⟨x, hs' hx⟩ : ↥(a : Set V)) = ⟨y, hs' hy⟩ := e.injective h1
    exact congrArg Subtype.val h2
  refine ⟨s'.image f, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [hf_apply x hx]
    exact (e ⟨x, hs' hx⟩).2
  · rw [Finset.coe_image]
    refine ⟨{ toEquiv := Equiv.Set.imageOfInjOn f (s' : Set V) hinj, map_rel_iff' := ?_ }⟩
    intro x y
    show G.Adj (f x.1) (f y.1) ↔ G.Adj x.1 y.1
    rw [hf_apply x.1 x.2, hf_apply y.1 y.2]
    exact e.map_rel_iff
  · intro x hx
    exact Finset.mem_image.mpr ⟨x, hx, hf_apply x hx⟩

/-- Every anchor-free finite simple graph is vertex induced covered by all non-empty induced subgraphs. -/
theorem simple_graph_is_vertex_induced_covered_of_anchor_free {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : simple_graph_is_anchor_free G)
    (s : Finset V) (hs : 0 < s.card) :
    simple_graph_is_vertex_induced_covered G (G.induce (s : Set V)) := by
  classical
  intro v
  by_cases huniv : s = Finset.univ
  · refine ⟨Finset.univ, Finset.mem_univ v, ?_⟩
    rw [huniv]
    exact ⟨SimpleGraph.Iso.refl⟩
  · have hlt : s.card < Fintype.card V := by
      rw [← Finset.card_eq_iff_eq_univ] at huniv
      exact lt_of_le_of_ne (Finset.card_le_univ s) huniv
    set C : Finset (Finset V) :=
      Finset.univ.filter (fun t => Nonempty (G.induce (t : Set V) ≃g G.induce (s : Set V))) with hC
    set A : Finset V := C.biUnion id with hA
    have hsC : s ∈ C := by
      rw [hC]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨SimpleGraph.Iso.refl⟩
    have hsub : s ⊆ A := by
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨s, hsC, hx⟩
    have hApos : 0 < A.card := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hs
      exact Finset.card_pos.mpr ⟨x, hsub hx⟩
    have hAuniv : A = Finset.univ := by
      by_contra hne
      have hAlt : A.card < Fintype.card V := by
        rw [← Finset.card_eq_iff_eq_univ] at hne
        exact lt_of_le_of_ne (Finset.card_le_univ A) hne
      have hCA := hG A hApos hAlt
      set CA : Finset (Finset V) :=
        Finset.univ.filter
          (fun t => Nonempty (G.induce (t : Set V) ≃g G.induce (A : Set V))) with hCAdef
      have hCAne : CA.card ≠ 1 := hCA
      have hA_mem : A ∈ CA := by
        rw [hCAdef]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨SimpleGraph.Iso.refl⟩
      obtain ⟨B, hBmem, hBne⟩ : ∃ B ∈ CA, B ≠ A := by
        by_contra hball
        push Not at hball
        have hsub' : CA ⊆ {A} := by
          intro B hB
          simp only [Finset.mem_singleton]
          exact hball B hB
        have hle : CA.card ≤ 1 := by
          simpa using Finset.card_le_card hsub'
        have h1 : 0 < CA.card := Finset.card_pos.mpr ⟨A, hA_mem⟩
        omega
      rw [hCAdef] at hBmem
      obtain ⟨-, hBiso⟩ := Finset.mem_filter.mp hBmem
      obtain ⟨eB⟩ := hBiso
      have hcardBA : B.card = A.card := by
        rw [← Fintype.card_coe B, ← Fintype.card_coe A]
        exact Fintype.card_congr eB.toEquiv
      have hBnotsub : ¬ B ⊆ A := by
        intro hBA
        have hBAeq : B = A := Finset.eq_of_subset_of_card_le hBA (le_of_eq hcardBA.symm)
        exact hBne hBAeq
      obtain ⟨w, hwB, hwA⟩ := Finset.not_subset.mp hBnotsub
      have huA : (eB ⟨w, hwB⟩ : ↥(A : Set V)).1 ∈ A := (eB ⟨w, hwB⟩).2
      obtain ⟨s', hs'C, hu's'⟩ := Finset.mem_biUnion.mp huA
      have hs'subA : s' ⊆ A := by
        intro x hx
        exact Finset.mem_biUnion.mpr ⟨s', hs'C, hx⟩
      obtain ⟨t, htBsub, htiso, htmem⟩ :=
        simple_graph_is_vertex_induced_covered_of_anchor_free_transport eB.symm s' hs'subA
      have htC : t ∈ C := by
        rw [hC]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨iso_t_s'⟩ := htiso
        rw [hC] at hs'C
        obtain ⟨iso_s'_s⟩ := (Finset.mem_filter.mp hs'C).2
        exact ⟨iso_s'_s.comp iso_t_s'.symm⟩
      have htA : t ⊆ A := by
        intro x hx
        exact Finset.mem_biUnion.mpr ⟨t, htC, hx⟩
      have hwt : w ∈ t := by
        have hmem := htmem (eB ⟨w, hwB⟩ : ↥(A : Set V)).1 hu's'
        have heq : (⟨(eB ⟨w, hwB⟩ : ↥(A : Set V)).1, hs'subA hu's'⟩ : ↥(A : Set V))
            = eB ⟨w, hwB⟩ := Subtype.ext rfl
        have hsymm : (eB.symm ⟨(eB ⟨w, hwB⟩ : ↥(A : Set V)).1, hs'subA hu's'⟩ : ↥(B : Set V))
            = ⟨w, hwB⟩ := by
          rw [heq]
          exact RelIso.symm_apply_apply eB ⟨w, hwB⟩
        rw [hsymm] at hmem
        exact hmem
      exact hwA (htA hwt)
    have hvA : v ∈ A := by
      rw [hAuniv]
      exact Finset.mem_univ v
    obtain ⟨s', hs'C, hvs'⟩ := Finset.mem_biUnion.mp hvA
    refine ⟨s', hvs', ?_⟩
    rw [hC] at hs'C
    exact (Finset.mem_filter.mp hs'C).2

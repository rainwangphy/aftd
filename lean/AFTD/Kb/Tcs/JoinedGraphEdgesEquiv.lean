import AFTD.Prelude

/-!
# joined_graph_edges_equiv

Topic: algorithms   Node: 0b53ded47782

Provenance: helper lemma. Helper for OP-2680, arXiv:2611.40522, Corollary 4; formalization of the one-point-sum comparison adversary.

When two vertex embeddings meet in at most one vertex, the edge set of the union of the mapped simple graphs is in bijection with the disjoint sum of the two original edge sets, with each edge mapped by its vertex embedding.
-/

open scoped Classical

theorem joined_graph_edges_equiv {X Y Z : Type*}
    (G1 : SimpleGraph X) (G2 : SimpleGraph Y) (f : X ↪ Z) (g : Y ↪ Z) (r : Z)
    (overlap : ∀ x y, f x = g y → f x = r) :
    ∃ e : (G1.edgeSet ⊕ G2.edgeSet) ≃ ((G1.map f ⊔ G2.map g).edgeSet),
      (∀ a, (e (Sum.inl a)).val = a.val.map f) ∧
      (∀ b, (e (Sum.inr b)).val = b.val.map g) := by
  classical
  let L : SimpleGraph Z := G1.map f
  let R : SimpleGraph Z := G2.map g
  let H : SimpleGraph Z := L ⊔ R
  have dis : Disjoint L.edgeSet R.edgeSet := by
    apply Set.disjoint_left.mpr
    intro edge hL hR
    induction edge using Sym2.inductionOn with
    | hf u v =>
      have ha : L.Adj u v := hL
      have hb : R.Adj u v := hR
      obtain ⟨x1,x2,hx,e1,e2⟩ := (SimpleGraph.map_adj f G1 u v).mp ha
      obtain ⟨y1,y2,hy,e3,e4⟩ := (SimpleGraph.map_adj g G2 u v).mp hb
      have ur : u = r := by
        have h := overlap x1 y1 (e1.trans e3.symm)
        simpa [e1] using h
      have vr : v = r := by
        have h := overlap x2 y2 (e2.trans e4.symm)
        simpa [e2] using h
      exact ha.ne (ur.trans vr.symm)
  let F : G1.edgeSet → H.edgeSet := fun a => ⟨a.val.map f, by
    have h : a.val.map f ∈ L.edgeSet := by
      rw [SimpleGraph.edgeSet_map]
      exact ⟨a.val,a.property,rfl⟩
    exact (SimpleGraph.edgeSet_mono (show L ≤ H from le_sup_left)) h⟩
  let K : G2.edgeSet → H.edgeSet := fun a => ⟨a.val.map g, by
    have h : a.val.map g ∈ R.edgeSet := by
      rw [SimpleGraph.edgeSet_map]
      exact ⟨a.val,a.property,rfl⟩
    exact (SimpleGraph.edgeSet_mono (show R ≤ H from le_sup_right)) h⟩
  let join : G1.edgeSet ⊕ G2.edgeSet → H.edgeSet := Sum.elim F K
  have jin : Function.Injective join := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have eq := congrArg Subtype.val h
        apply congrArg Sum.inl
        apply Subtype.ext
        exact (Sym2.map.injective f.injective) eq
      | inr b =>
        have eq := congrArg Subtype.val h
        have hL : (F a).val ∈ L.edgeSet := by
          rw [SimpleGraph.edgeSet_map]; exact ⟨a.val,a.property,rfl⟩
        have hR : (K b).val ∈ R.edgeSet := by
          rw [SimpleGraph.edgeSet_map]; exact ⟨b.val,b.property,rfl⟩
        exact (Set.disjoint_left.mp dis hL (eq.symm ▸ hR)).elim
    | inr a =>
      cases b with
      | inl b =>
        have eq := congrArg Subtype.val h
        have hR : (K a).val ∈ R.edgeSet := by
          rw [SimpleGraph.edgeSet_map]; exact ⟨a.val,a.property,rfl⟩
        have hL : (F b).val ∈ L.edgeSet := by
          rw [SimpleGraph.edgeSet_map]; exact ⟨b.val,b.property,rfl⟩
        exact (Set.disjoint_left.mp dis hL (eq ▸ hR)).elim
      | inr b =>
        have eq := congrArg Subtype.val h
        apply congrArg Sum.inr
        apply Subtype.ext
        exact (Sym2.map.injective g.injective) eq
  have jsur : Function.Surjective join := by
    intro h
    have mem : h.val ∈ L.edgeSet ∪ R.edgeSet := by
      have hp := h.property
      change h.val ∈ (L ⊔ R).edgeSet at hp
      simpa only [SimpleGraph.edgeSet_sup] using hp
    rcases mem with hl | hr
    · rw [SimpleGraph.edgeSet_map] at hl
      obtain ⟨x,hx,eq⟩ := hl
      refine ⟨Sum.inl ⟨x,hx⟩,?_⟩
      apply Subtype.ext
      exact eq
    · rw [SimpleGraph.edgeSet_map] at hr
      obtain ⟨x,hx,eq⟩ := hr
      refine ⟨Sum.inr ⟨x,hx⟩,?_⟩
      apply Subtype.ext
      exact eq
  refine ⟨Equiv.ofBijective join ⟨jin,jsur⟩,?_,?_⟩ <;> intro <;> rfl

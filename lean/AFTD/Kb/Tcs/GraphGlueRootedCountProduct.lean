import AFTD.Prelude
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# graph_glue_rooted_count_product

Topic: graphs   Node: 8882fa4f362f

Provenance: helper lemma. Rooted connected-set counting under one-root gluing, toward arXiv:2612.00029, Conjecture 1.

For any finite graphs H and K glued at x and r, the number of connected induced vertex sets through the glued root is the product of the corresponding rooted counts in H and K.
-/

private theorem ggrstand_graph_walk_maps_to_reachable_of_adj_or_eq
    {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (hf : ∀ u v, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v)) :
    ∀ {u v : V}, G.Walk u v → H.Reachable (f u) (f v) := by
  intro u v p
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons u v w huv p ih =>
      rcases hf u v huv with heq | hadj
      · rw [heq]
        exact ih
      · exact hadj.reachable.trans ih

private theorem ggrstand_graph_glue_left_projection_connected
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (S : Set (V ⊕ {w : W // w ≠ r}))
    (hx : Sum.inl x ∈ S)
    (hS : ((graph_glue_at_root H K x r).induce S).Connected) :
    (H.induce {u | Sum.inl u ∈ S}).Connected := by
  let F : S → {u : V // Sum.inl u ∈ S} := fun z =>
    match z with
    | ⟨Sum.inl a, ha⟩ => ⟨a,ha⟩
    | ⟨Sum.inr _, _⟩ => ⟨x,hx⟩
  have hf : ∀ a b : S, ((graph_glue_at_root H K x r).induce S).Adj a b →
      F a = F b ∨ (H.induce {u | Sum.inl u ∈ S}).Adj (F a) (F b) := by
    intro ⟨a,ha⟩ ⟨b,hb⟩ hab
    change (graph_glue_at_root H K x r).Adj a b at hab
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        right
        change H.Adj a b
        simp [graph_glue_at_root, SimpleGraph.fromRel_adj, H.adj_comm] at hab
        exact hab.2
      | inr b =>
        left
        apply Subtype.ext
        change a=x
        simp [graph_glue_at_root, SimpleGraph.fromRel_adj] at hab
        rcases hab with h | h <;> exact h.1
    | inr a =>
      cases b with
      | inl b =>
        left
        apply Subtype.ext
        change x=b
        simp [graph_glue_at_root, SimpleGraph.fromRel_adj] at hab
        rcases hab with h | h <;> exact h.1.symm
      | inr b =>
        left
        rfl
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨x,hx⟩, ?_⟩
  rintro ⟨v,hv⟩
  obtain ⟨p⟩ := hS.preconnected ⟨Sum.inl x,hx⟩ ⟨Sum.inl v,hv⟩
  have hh := ggrstand_graph_walk_maps_to_reachable_of_adj_or_eq _ _ F hf p
  exact hh

private theorem ggrstand_graph_glue_right_projection_connected
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (S : Set (V ⊕ {w : W // w ≠ r}))
    (hx : Sum.inl x ∈ S)
    (hS : ((graph_glue_at_root H K x r).induce S).Connected) :
    (K.induce {w | (w=r ∧ Sum.inl x∈S) ∨
      ∃ v : {w : W // w ≠ r}, v.val=w ∧ Sum.inr v∈S}).Connected := by
  let T : Set W := {w | (w=r ∧ Sum.inl x∈S) ∨
      ∃ v : {w : W // w ≠ r}, v.val=w ∧ Sum.inr v∈S}
  let F : S → T := fun z =>
    match z with
    | ⟨Sum.inl _, _⟩ => ⟨r,Or.inl ⟨rfl,hx⟩⟩
    | ⟨Sum.inr v, hv⟩ => ⟨v.val,Or.inr ⟨v,rfl,hv⟩⟩
  have hf : ∀ a b : S, ((graph_glue_at_root H K x r).induce S).Adj a b →
      F a = F b ∨ (K.induce T).Adj (F a) (F b) := by
    intro ⟨a,ha⟩ ⟨b,hb⟩ hab
    change (graph_glue_at_root H K x r).Adj a b at hab
    cases a with
    | inl a =>
      cases b with
      | inl b => left; rfl
      | inr b =>
        right
        change K.Adj r b.val
        simp [graph_glue_at_root, SimpleGraph.fromRel_adj, K.adj_comm] at hab
        exact hab.2
    | inr a =>
      cases b with
      | inl b =>
        right
        change K.Adj a.val r
        simp [graph_glue_at_root, SimpleGraph.fromRel_adj, K.adj_comm] at hab
        exact hab.2.symm
      | inr b =>
        right
        change K.Adj a.val b.val
        simp [graph_glue_at_root, SimpleGraph.fromRel_adj, K.adj_comm] at hab
        exact hab.2
  change (K.induce T).Connected
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨r,Or.inl ⟨rfl,hx⟩⟩, ?_⟩
  rintro ⟨w,hw⟩
  rcases hw with ⟨heq,_⟩ | ⟨v,heq,hv⟩
  · subst w
    exact SimpleGraph.Reachable.rfl
  · subst w
    obtain ⟨p⟩ := hS.preconnected ⟨Sum.inl x,hx⟩ ⟨Sum.inr v,hv⟩
    have hh := ggrstand_graph_walk_maps_to_reachable_of_adj_or_eq _ _ F hf p
    exact hh

private def ggrstand_graph_glue_left_hom {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) :
    H →g graph_glue_at_root H K x r where
  toFun := Sum.inl
  map_rel' := by
    intro a b hab
    simp [graph_glue_at_root, SimpleGraph.fromRel_adj, H.ne_of_adj hab, hab]

private def ggrstand_graph_glue_right_vertex {V W : Type*} [DecidableEq W]
    (x : V) (r w : W) : V ⊕ {z : W // z ≠ r} :=
  if h : w = r then Sum.inl x else Sum.inr ⟨w,h⟩

private def ggrstand_graph_glue_right_hom {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) :
    K →g graph_glue_at_root H K x r where
  toFun := ggrstand_graph_glue_right_vertex x r
  map_rel' := by
    intro a b hab
    by_cases ha : a=r <;> by_cases hb : b=r
    · subst a; subst b; exact (K.irrefl hab).elim
    · subst a
      simp [ggrstand_graph_glue_right_vertex, hb, graph_glue_at_root, SimpleGraph.fromRel_adj, hab]
    · subst b
      simp [ggrstand_graph_glue_right_vertex, ha, graph_glue_at_root, SimpleGraph.fromRel_adj, hab]
    · simp [ggrstand_graph_glue_right_vertex, ha, hb, graph_glue_at_root, SimpleGraph.fromRel_adj,
        K.ne_of_adj hab, hab]

private theorem ggrstand_graph_glue_connected_of_connected_projections
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (S : Set (V ⊕ {w : W // w ≠ r})) (hx : Sum.inl x ∈ S)
    (hL : (H.induce {u | Sum.inl u ∈ S}).Connected)
    (hR : (K.induce {w | ggrstand_graph_glue_right_vertex x r w ∈ S}).Connected) :
    ((graph_glue_at_root H K x r).induce S).Connected := by
  let L : Set V := {u | Sum.inl u ∈ S}
  let R : Set W := {w | ggrstand_graph_glue_right_vertex x r w ∈ S}
  have hLmap : Set.MapsTo (ggrstand_graph_glue_left_hom H K x r) L S := by
    intro a ha
    exact ha
  have hRmap : Set.MapsTo (ggrstand_graph_glue_right_hom H K x r) R S := by
    intro a ha
    exact ha
  change (H.induce L).Connected at hL
  change (K.induce R).Connected at hR
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨Sum.inl x,hx⟩, ?_⟩
  rintro ⟨z,hz⟩
  cases z with
  | inl a =>
    have hxa : x∈L := hx
    have haa : a∈L := hz
    have reach := (hL.preconnected ⟨x,hxa⟩ ⟨a,haa⟩).map
      (SimpleGraph.induceHom (ggrstand_graph_glue_left_hom H K x r) hLmap)
    exact reach
  | inr v =>
    have hr : r∈R := by
      simpa [R,ggrstand_graph_glue_right_vertex] using hx
    have hv : v.val∈R := by
      simpa [R,ggrstand_graph_glue_right_vertex,v.property] using hz
    have reach := (hR.preconnected ⟨r,hr⟩ ⟨v.val,hv⟩).map
      (SimpleGraph.induceHom (ggrstand_graph_glue_right_hom H K x r) hRmap)
    simpa [SimpleGraph.induceHom,Set.MapsTo.restrict,Subtype.map,ggrstand_graph_glue_right_hom,
      ggrstand_graph_glue_right_vertex,v.property] using reach

private theorem ggrstand_graph_glue_right_projection_set
    {V W : Type*} [DecidableEq W]
    (x : V) (r : W) (S : Set (V ⊕ {w : W // w ≠ r})) :
    {w | ggrstand_graph_glue_right_vertex x r w ∈ S} =
      {w | (w=r ∧ Sum.inl x∈S) ∨
        ∃ v : {w : W // w ≠ r}, v.val=w ∧ Sum.inr v∈S} := by
  ext w
  simp only [Set.mem_setOf_eq]
  by_cases h : w=r
  · subst w
    simp [ggrstand_graph_glue_right_vertex]
  · simp only [ggrstand_graph_glue_right_vertex, dif_neg h]
    constructor
    · intro hw
      exact Or.inr ⟨⟨w,h⟩,rfl,hw⟩
    · intro hw
      rcases hw with ⟨heq,_⟩ | ⟨v,heq,hv⟩
      · exact (h heq).elim
      · subst w
        simpa using hv

private theorem ggrstand_graph_glue_rooted_set_connected_iff
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (S : Set (V ⊕ {w : W // w ≠ r})) (hx : Sum.inl x ∈ S) :
    ((graph_glue_at_root H K x r).induce S).Connected ↔
      (H.induce {u | Sum.inl u ∈ S}).Connected ∧
      (K.induce {w | ggrstand_graph_glue_right_vertex x r w ∈ S}).Connected := by
  constructor
  · intro hS
    constructor
    · exact ggrstand_graph_glue_left_projection_connected H K x r S hx hS
    · rw [ggrstand_graph_glue_right_projection_set]
      exact ggrstand_graph_glue_right_projection_connected H K x r S hx hS
  · rintro ⟨hL,hR⟩
    exact ggrstand_graph_glue_connected_of_connected_projections H K x r S hx hL hR

example : ggrstand_graph_glue_right_vertex (3 : ℕ) 1 1 = Sum.inl 3 ∧
    ggrstand_graph_glue_right_vertex (3 : ℕ) 1 2 = Sum.inr ⟨2, by decide⟩ := by
  simp [ggrstand_graph_glue_right_vertex]

private noncomputable def ggrstand_glue_left_finset {V W : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq W] (r : W) (S : Finset (V ⊕ {w : W // w ≠ r})) : Finset V := by
  classical exact Finset.univ.filter (fun v => Sum.inl v ∈ S)

private noncomputable def ggrstand_glue_right_finset {V W : Type*} [Fintype W] [DecidableEq V]
    [DecidableEq W] (x : V) (r : W)
    (S : Finset (V ⊕ {w : W // w ≠ r})) : Finset W := by
  classical exact Finset.univ.filter (fun w => ggrstand_graph_glue_right_vertex x r w ∈ S)

private noncomputable def ggrstand_glue_combine_finsets {V W : Type*} [DecidableEq V] [DecidableEq W]
    (x : V) (r : W) (L : Finset V) (R : Finset W) :
    Finset (V ⊕ {w : W // w ≠ r}) := by
  classical exact (L.image Sum.inl) ∪ (R.image (ggrstand_graph_glue_right_vertex x r))

@[simp] private theorem ggrstand_mem_glue_left_finset {V W : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq W] (r : W) (S : Finset (V ⊕ {w : W // w ≠ r})) (v : V) :
    v ∈ ggrstand_glue_left_finset r S ↔ Sum.inl v ∈ S := by
  classical simp [ggrstand_glue_left_finset]

@[simp] private theorem ggrstand_mem_glue_right_finset {V W : Type*} [Fintype W] [DecidableEq V]
    [DecidableEq W] (x : V) (r : W)
    (S : Finset (V ⊕ {w : W // w ≠ r})) (w : W) :
    w ∈ ggrstand_glue_right_finset x r S ↔ ggrstand_graph_glue_right_vertex x r w ∈ S := by
  classical simp [ggrstand_glue_right_finset]

private theorem ggrstand_glue_right_vertex_injective {V W : Type*} [DecidableEq W]
    (x : V) (r : W) : Function.Injective (ggrstand_graph_glue_right_vertex x r) := by
  intro a b eq
  by_cases ha : a=r <;> by_cases hb : b=r
  · exact ha.trans hb.symm
  · simp [ggrstand_graph_glue_right_vertex, ha, hb] at eq
  · simp [ggrstand_graph_glue_right_vertex, ha, hb] at eq
  · simpa [ggrstand_graph_glue_right_vertex, ha, hb] using eq

private theorem ggrstand_glue_finsets_reconstruct {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (x : V) (r : W)
    (S : Finset (V ⊕ {w : W // w ≠ r})) :
    ggrstand_glue_combine_finsets x r (ggrstand_glue_left_finset r S) (ggrstand_glue_right_finset x r S) = S := by
  classical
  ext z
  simp only [ggrstand_glue_combine_finsets, Finset.mem_union, Finset.mem_image,
    ggrstand_mem_glue_left_finset, ggrstand_mem_glue_right_finset]
  constructor
  · rintro (⟨a,ha,rfl⟩ | ⟨w,hw,rfl⟩) <;> assumption
  · intro hz
    cases z with
    | inl v => exact Or.inl ⟨v,hz,rfl⟩
    | inr v =>
      right
      refine ⟨v.val,?_,?_⟩
      · simpa [ggrstand_graph_glue_right_vertex,v.property] using hz
      · simp [ggrstand_graph_glue_right_vertex,v.property]

private theorem ggrstand_glue_left_combine {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (x : V) (r : W) (L : Finset V) (R : Finset W) (hx : x∈L) :
    ggrstand_glue_left_finset r (ggrstand_glue_combine_finsets x r L R) = L := by
  classical
  ext v
  rw [ggrstand_mem_glue_left_finset]
  simp only [ggrstand_glue_combine_finsets, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨a,ha,heq⟩ | ⟨w,hw,heq⟩)
    · cases heq
      exact ha
    · by_cases h : w=r
      · subst w
        simp [ggrstand_graph_glue_right_vertex] at heq
        subst v
        exact hx
      · simp [ggrstand_graph_glue_right_vertex,h] at heq
  · intro hv
    exact Or.inl ⟨v,hv,rfl⟩

private theorem ggrstand_glue_right_combine {V W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W]
    (x : V) (r : W) (L : Finset V) (R : Finset W) (hr : r∈R) :
    ggrstand_glue_right_finset x r (ggrstand_glue_combine_finsets x r L R) = R := by
  classical
  ext w
  rw [ggrstand_mem_glue_right_finset]
  simp only [ggrstand_glue_combine_finsets, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨a,ha,heq⟩ | ⟨b,hb,heq⟩)
    · by_cases h : w=r
      · subst w; exact hr
      · simp [ggrstand_graph_glue_right_vertex,h] at heq
    · have eq : b=w := ggrstand_glue_right_vertex_injective x r heq
      rwa [eq] at hb
  · intro hw
    exact Or.inr ⟨w,hw,rfl⟩

private theorem ggrstand_glue_rooted_finset_connected_iff
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (S : Finset (V ⊕ {w : W // w ≠ r})) (hx : Sum.inl x ∈ S) :
    ((graph_glue_at_root H K x r).induce (S : Set _)).Connected ↔
      (H.induce (ggrstand_glue_left_finset r S : Set V)).Connected ∧
      (K.induce (ggrstand_glue_right_finset x r S : Set W)).Connected := by
  have hL : (ggrstand_glue_left_finset r S : Set V) = {u | Sum.inl u ∈ (S : Set (V ⊕ {w : W // w ≠ r}))} := by
    ext u; simp
  have hR : (ggrstand_glue_right_finset x r S : Set W) =
      {w | ggrstand_graph_glue_right_vertex x r w ∈ (S : Set _)} := by
    ext w; simp
  rw [hL,hR]
  exact ggrstand_graph_glue_rooted_set_connected_iff H K x r (S : Set _) hx

theorem graph_glue_rooted_count_product
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) :
    connected_vertex_subset_count_through (graph_glue_at_root H K x r) (Sum.inl x) =
      connected_vertex_subset_count_through H x * connected_vertex_subset_count_through K r := by
  classical
  let A : Finset (Finset (V ⊕ {w : W // w ≠ r})) :=
    Finset.univ.filter (fun S => Sum.inl x ∈ S ∧
      ((graph_glue_at_root H K x r).induce (S : Set _)).Connected)
  let B : Finset (Finset V) := Finset.univ.filter (fun S => x ∈ S ∧ (H.induce (S : Set _)).Connected)
  let C : Finset (Finset W) := Finset.univ.filter (fun S => r ∈ S ∧ (K.induce (S : Set _)).Connected)
  have eqA : connected_vertex_subset_count_through (graph_glue_at_root H K x r) (Sum.inl x) = A.card := by
    unfold connected_vertex_subset_count_through A
    congr 1
    ext S
    simp
  have eqB : connected_vertex_subset_count_through H x = B.card := by
    unfold connected_vertex_subset_count_through B
    congr 1
    ext S
    simp
  have eqC : connected_vertex_subset_count_through K r = C.card := by
    unfold connected_vertex_subset_count_through C
    congr 1
    ext S
    simp
  rw [eqA,eqB,eqC]
  rw [← Finset.card_product]
  apply Finset.card_bij' (fun S _ => (ggrstand_glue_left_finset r S, ggrstand_glue_right_finset x r S))
    (fun p _ => ggrstand_glue_combine_finsets x r p.1 p.2)
  · intro S hS
    have hs : Sum.inl x ∈ S ∧ ((graph_glue_at_root H K x r).induce (S : Set _)).Connected := by
      simpa [A] using hS
    have hc := (ggrstand_glue_rooted_finset_connected_iff H K x r S hs.1).mp hs.2
    apply Finset.mem_product.mpr
    constructor
    · simp [B, hs.1, hc.1]
    · simp [C, ggrstand_graph_glue_right_vertex, hs.1, hc.2]
  · intro p hp
    have hp' := Finset.mem_product.mp hp
    have hL : x∈p.1 ∧ (H.induce (p.1 : Set _)).Connected := by simpa [B] using hp'.1
    have hR : r∈p.2 ∧ (K.induce (p.2 : Set _)).Connected := by simpa [C] using hp'.2
    let S := ggrstand_glue_combine_finsets x r p.1 p.2
    have hx : Sum.inl x ∈ S := by
      simp [S, ggrstand_glue_combine_finsets, hL.1]
    have hc : ((graph_glue_at_root H K x r).induce (S : Set _)).Connected := by
      apply (ggrstand_glue_rooted_finset_connected_iff H K x r S hx).mpr
      dsimp [S]
      rw [ggrstand_glue_left_combine x r p.1 p.2 hL.1, ggrstand_glue_right_combine x r p.1 p.2 hR.1]
      exact ⟨hL.2,hR.2⟩
    simpa [A,S] using And.intro hx hc
  · intro S hS
    exact ggrstand_glue_finsets_reconstruct x r S
  · intro p hp
    have hp' := Finset.mem_product.mp hp
    have hL : x∈p.1 := by simpa [B] using (Finset.mem_filter.mp hp'.1).2.1
    have hR : r∈p.2 := by simpa [C] using (Finset.mem_filter.mp hp'.2).2.1
    apply Prod.ext
    · exact ggrstand_glue_left_combine x r p.1 p.2 hL
    · exact ggrstand_glue_right_combine x r p.1 p.2 hR

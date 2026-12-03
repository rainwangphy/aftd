import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# graph_glue_connected_induced_count

Topic: graphs   Node: f2dfa6c698f7

Provenance: helper lemma. Connected induced-set gluing formula, arXiv:2612.00029, Lemma 6(a).

For graphs H and K glued at x and r respectively, the number of nonempty connected induced sets is N(H)+N(K)-1+(h(H,x)-1)(h(K,r)-1).
-/

private theorem ggcfull_graph_walk_stays_in_closed_region
    {V : Type*} (G : SimpleGraph V) (A : V → Prop)
    (closed : ∀ u v, G.Adj u v → A u → A v) :
    ∀ {u v : V} (p : G.Walk u v), A u → A v := by
  intro u v p
  induction p with
  | nil => exact id
  | @cons u v w huv p ih =>
      intro hu
      exact ih (closed u v huv hu)

private theorem ggcfull_graph_glue_connected_set_crosses_root
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (S : Set (V ⊕ {w : W // w ≠ r}))
    (hS : ((graph_glue_at_root H K x r).induce S).Connected)
    (u : V) (v : {w : W // w ≠ r})
    (hu : Sum.inl u ∈ S) (hv : Sum.inr v ∈ S) : Sum.inl x ∈ S := by
  by_contra hx
  let A : S → Prop := fun z => ∃ a : V, z.val=Sum.inl a
  have hclosed : ∀ a b : S, ((graph_glue_at_root H K x r).induce S).Adj a b → A a → A b := by
    intro a b hab ha
    obtain ⟨aa, haa⟩ := ha
    change (graph_glue_at_root H K x r).Adj a.val b.val at hab
    cases hb : b.val with
    | inl bb => exact ⟨bb,hb⟩
    | inr bb =>
      rw [haa,hb] at hab
      simp [graph_glue_at_root, SimpleGraph.fromRel_adj] at hab
      have heq : aa=x := by
        rcases hab with h | h
        · exact h.1
        · exact h.1
      have : Sum.inl x ∈ S := by
        have hm := a.property
        rw [haa,heq] at hm
        exact hm
      exact (hx this).elim
  obtain ⟨p⟩ := hS.preconnected ⟨Sum.inl u, hu⟩ ⟨Sum.inr v, hv⟩
  have hh := ggcfull_graph_walk_stays_in_closed_region _ A hclosed p ⟨u,rfl⟩
  simp [A] at hh

private theorem ggcfull_graph_walk_maps_to_reachable_of_adj_or_eq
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

private theorem ggcfull_graph_glue_left_projection_connected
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
  have hh := ggcfull_graph_walk_maps_to_reachable_of_adj_or_eq _ _ F hf p
  exact hh

private theorem ggcfull_graph_glue_right_projection_connected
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
    have hh := ggcfull_graph_walk_maps_to_reachable_of_adj_or_eq _ _ F hf p
    exact hh

private def ggcfull_graph_glue_left_hom {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) :
    H →g graph_glue_at_root H K x r where
  toFun := Sum.inl
  map_rel' := by
    intro a b hab
    simp [graph_glue_at_root, SimpleGraph.fromRel_adj, H.ne_of_adj hab, hab]

private def ggcfull_graph_glue_right_vertex {V W : Type*} [DecidableEq W]
    (x : V) (r w : W) : V ⊕ {z : W // z ≠ r} :=
  if h : w = r then Sum.inl x else Sum.inr ⟨w,h⟩

private def ggcfull_graph_glue_right_hom {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) :
    K →g graph_glue_at_root H K x r where
  toFun := ggcfull_graph_glue_right_vertex x r
  map_rel' := by
    intro a b hab
    by_cases ha : a=r <;> by_cases hb : b=r
    · subst a; subst b; exact (K.irrefl hab).elim
    · subst a
      simp [ggcfull_graph_glue_right_vertex, hb, graph_glue_at_root, SimpleGraph.fromRel_adj, hab]
    · subst b
      simp [ggcfull_graph_glue_right_vertex, ha, graph_glue_at_root, SimpleGraph.fromRel_adj, hab]
    · simp [ggcfull_graph_glue_right_vertex, ha, hb, graph_glue_at_root, SimpleGraph.fromRel_adj,
        K.ne_of_adj hab, hab]

private theorem ggcfull_graph_glue_connected_of_connected_projections
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (S : Set (V ⊕ {w : W // w ≠ r})) (hx : Sum.inl x ∈ S)
    (hL : (H.induce {u | Sum.inl u ∈ S}).Connected)
    (hR : (K.induce {w | ggcfull_graph_glue_right_vertex x r w ∈ S}).Connected) :
    ((graph_glue_at_root H K x r).induce S).Connected := by
  let L : Set V := {u | Sum.inl u ∈ S}
  let R : Set W := {w | ggcfull_graph_glue_right_vertex x r w ∈ S}
  have hLmap : Set.MapsTo (ggcfull_graph_glue_left_hom H K x r) L S := by
    intro a ha
    exact ha
  have hRmap : Set.MapsTo (ggcfull_graph_glue_right_hom H K x r) R S := by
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
      (SimpleGraph.induceHom (ggcfull_graph_glue_left_hom H K x r) hLmap)
    exact reach
  | inr v =>
    have hr : r∈R := by
      simpa [R,ggcfull_graph_glue_right_vertex] using hx
    have hv : v.val∈R := by
      simpa [R,ggcfull_graph_glue_right_vertex,v.property] using hz
    have reach := (hR.preconnected ⟨r,hr⟩ ⟨v.val,hv⟩).map
      (SimpleGraph.induceHom (ggcfull_graph_glue_right_hom H K x r) hRmap)
    simpa [SimpleGraph.induceHom,Set.MapsTo.restrict,Subtype.map,ggcfull_graph_glue_right_hom,
      ggcfull_graph_glue_right_vertex,v.property] using reach

private theorem ggcfull_graph_glue_right_projection_set
    {V W : Type*} [DecidableEq W]
    (x : V) (r : W) (S : Set (V ⊕ {w : W // w ≠ r})) :
    {w | ggcfull_graph_glue_right_vertex x r w ∈ S} =
      {w | (w=r ∧ Sum.inl x∈S) ∨
        ∃ v : {w : W // w ≠ r}, v.val=w ∧ Sum.inr v∈S} := by
  ext w
  simp only [Set.mem_setOf_eq]
  by_cases h : w=r
  · subst w
    simp [ggcfull_graph_glue_right_vertex]
  · simp only [ggcfull_graph_glue_right_vertex, dif_neg h]
    constructor
    · intro hw
      exact Or.inr ⟨⟨w,h⟩,rfl,hw⟩
    · intro hw
      rcases hw with ⟨heq,_⟩ | ⟨v,heq,hv⟩
      · exact (h heq).elim
      · subst w
        simpa using hv

private theorem ggcfull_graph_glue_rooted_set_connected_iff
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (S : Set (V ⊕ {w : W // w ≠ r})) (hx : Sum.inl x ∈ S) :
    ((graph_glue_at_root H K x r).induce S).Connected ↔
      (H.induce {u | Sum.inl u ∈ S}).Connected ∧
      (K.induce {w | ggcfull_graph_glue_right_vertex x r w ∈ S}).Connected := by
  constructor
  · intro hS
    constructor
    · exact ggcfull_graph_glue_left_projection_connected H K x r S hx hS
    · rw [ggcfull_graph_glue_right_projection_set]
      exact ggcfull_graph_glue_right_projection_connected H K x r S hx hS
  · rintro ⟨hL,hR⟩
    exact ggcfull_graph_glue_connected_of_connected_projections H K x r S hx hL hR

private noncomputable def ggcfull_glue_left_finset {V W : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq W] (r : W) (S : Finset (V ⊕ {w : W // w ≠ r})) : Finset V := by
  classical exact Finset.univ.filter (fun v => Sum.inl v ∈ S)

private noncomputable def ggcfull_glue_right_finset {V W : Type*} [Fintype W] [DecidableEq V]
    [DecidableEq W] (x : V) (r : W)
    (S : Finset (V ⊕ {w : W // w ≠ r})) : Finset W := by
  classical exact Finset.univ.filter (fun w => ggcfull_graph_glue_right_vertex x r w ∈ S)

private noncomputable def ggcfull_glue_combine_finsets {V W : Type*} [DecidableEq V] [DecidableEq W]
    (x : V) (r : W) (L : Finset V) (R : Finset W) :
    Finset (V ⊕ {w : W // w ≠ r}) := by
  classical exact (L.image Sum.inl) ∪ (R.image (ggcfull_graph_glue_right_vertex x r))

@[simp] private theorem ggcfull_mem_glue_left_finset {V W : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq W] (r : W) (S : Finset (V ⊕ {w : W // w ≠ r})) (v : V) :
    v ∈ ggcfull_glue_left_finset r S ↔ Sum.inl v ∈ S := by
  classical simp [ggcfull_glue_left_finset]

@[simp] private theorem ggcfull_mem_glue_right_finset {V W : Type*} [Fintype W] [DecidableEq V]
    [DecidableEq W] (x : V) (r : W)
    (S : Finset (V ⊕ {w : W // w ≠ r})) (w : W) :
    w ∈ ggcfull_glue_right_finset x r S ↔ ggcfull_graph_glue_right_vertex x r w ∈ S := by
  classical simp [ggcfull_glue_right_finset]

private theorem ggcfull_glue_right_vertex_injective {V W : Type*} [DecidableEq W]
    (x : V) (r : W) : Function.Injective (ggcfull_graph_glue_right_vertex x r) := by
  intro a b eq
  by_cases ha : a=r <;> by_cases hb : b=r
  · exact ha.trans hb.symm
  · simp [ggcfull_graph_glue_right_vertex, ha, hb] at eq
  · simp [ggcfull_graph_glue_right_vertex, ha, hb] at eq
  · simpa [ggcfull_graph_glue_right_vertex, ha, hb] using eq

private theorem ggcfull_glue_finsets_reconstruct {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (x : V) (r : W)
    (S : Finset (V ⊕ {w : W // w ≠ r})) :
    ggcfull_glue_combine_finsets x r (ggcfull_glue_left_finset r S) (ggcfull_glue_right_finset x r S) = S := by
  classical
  ext z
  simp only [ggcfull_glue_combine_finsets, Finset.mem_union, Finset.mem_image,
    ggcfull_mem_glue_left_finset, ggcfull_mem_glue_right_finset]
  constructor
  · rintro (⟨a,ha,rfl⟩ | ⟨w,hw,rfl⟩) <;> assumption
  · intro hz
    cases z with
    | inl v => exact Or.inl ⟨v,hz,rfl⟩
    | inr v =>
      right
      refine ⟨v.val,?_,?_⟩
      · simpa [ggcfull_graph_glue_right_vertex,v.property] using hz
      · simp [ggcfull_graph_glue_right_vertex,v.property]

private theorem ggcfull_glue_left_combine {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (x : V) (r : W) (L : Finset V) (R : Finset W) (hx : x∈L) :
    ggcfull_glue_left_finset r (ggcfull_glue_combine_finsets x r L R) = L := by
  classical
  ext v
  rw [ggcfull_mem_glue_left_finset]
  simp only [ggcfull_glue_combine_finsets, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨a,ha,heq⟩ | ⟨w,hw,heq⟩)
    · cases heq
      exact ha
    · by_cases h : w=r
      · subst w
        simp [ggcfull_graph_glue_right_vertex] at heq
        subst v
        exact hx
      · simp [ggcfull_graph_glue_right_vertex,h] at heq
  · intro hv
    exact Or.inl ⟨v,hv,rfl⟩

private theorem ggcfull_glue_right_combine {V W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W]
    (x : V) (r : W) (L : Finset V) (R : Finset W) (hr : r∈R) :
    ggcfull_glue_right_finset x r (ggcfull_glue_combine_finsets x r L R) = R := by
  classical
  ext w
  rw [ggcfull_mem_glue_right_finset]
  simp only [ggcfull_glue_combine_finsets, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨a,ha,heq⟩ | ⟨b,hb,heq⟩)
    · by_cases h : w=r
      · subst w; exact hr
      · simp [ggcfull_graph_glue_right_vertex,h] at heq
    · have eq : b=w := ggcfull_glue_right_vertex_injective x r heq
      rwa [eq] at hb
  · intro hw
    exact Or.inr ⟨w,hw,rfl⟩

private theorem ggcfull_glue_rooted_finset_connected_iff
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (S : Finset (V ⊕ {w : W // w ≠ r})) (hx : Sum.inl x ∈ S) :
    ((graph_glue_at_root H K x r).induce (S : Set _)).Connected ↔
      (H.induce (ggcfull_glue_left_finset r S : Set V)).Connected ∧
      (K.induce (ggcfull_glue_right_finset x r S : Set W)).Connected := by
  have hL : (ggcfull_glue_left_finset r S : Set V) = {u | Sum.inl u ∈ (S : Set (V ⊕ {w : W // w ≠ r}))} := by
    ext u; simp
  have hR : (ggcfull_glue_right_finset x r S : Set W) =
      {w | ggcfull_graph_glue_right_vertex x r w ∈ (S : Set _)} := by
    ext w; simp
  rw [hL,hR]
  exact ggcfull_graph_glue_rooted_set_connected_iff H K x r (S : Set _) hx

private theorem ggcfull_graph_glue_rooted_count_product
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
  apply Finset.card_bij' (fun S _ => (ggcfull_glue_left_finset r S, ggcfull_glue_right_finset x r S))
    (fun p _ => ggcfull_glue_combine_finsets x r p.1 p.2)
  · intro S hS
    have hs : Sum.inl x ∈ S ∧ ((graph_glue_at_root H K x r).induce (S : Set _)).Connected := by
      simpa [A] using hS
    have hc := (ggcfull_glue_rooted_finset_connected_iff H K x r S hs.1).mp hs.2
    apply Finset.mem_product.mpr
    constructor
    · simp [B, hs.1, hc.1]
    · simp [C, ggcfull_graph_glue_right_vertex, hs.1, hc.2]
  · intro p hp
    have hp' := Finset.mem_product.mp hp
    have hL : x∈p.1 ∧ (H.induce (p.1 : Set _)).Connected := by simpa [B] using hp'.1
    have hR : r∈p.2 ∧ (K.induce (p.2 : Set _)).Connected := by simpa [C] using hp'.2
    let S := ggcfull_glue_combine_finsets x r p.1 p.2
    have hx : Sum.inl x ∈ S := by
      simp [S, ggcfull_glue_combine_finsets, hL.1]
    have hc : ((graph_glue_at_root H K x r).induce (S : Set _)).Connected := by
      apply (ggcfull_glue_rooted_finset_connected_iff H K x r S hx).mpr
      dsimp [S]
      rw [ggcfull_glue_left_combine x r p.1 p.2 hL.1, ggcfull_glue_right_combine x r p.1 p.2 hR.1]
      exact ⟨hL.2,hR.2⟩
    simpa [A,S] using And.intro hx hc
  · intro S hS
    exact ggcfull_glue_finsets_reconstruct x r S
  · intro p hp
    have hp' := Finset.mem_product.mp hp
    have hL : x∈p.1 := by simpa [B] using (Finset.mem_filter.mp hp'.1).2.1
    have hR : r∈p.2 := by simpa [C] using (Finset.mem_filter.mp hp'.2).2.1
    apply Prod.ext
    · exact ggcfull_glue_left_combine x r p.1 p.2 hL
    · exact ggcfull_glue_right_combine x r p.1 p.2 hR

private theorem ggcfull_graph_glue_root_avoiding_set_one_side
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (S : Set (V ⊕ {w : W // w ≠ r}))
    (hS : ((graph_glue_at_root H K x r).induce S).Connected)
    (hx : Sum.inl x ∉ S) :
    (∀ v : {w : W // w ≠ r}, Sum.inr v ∉ S) ∨ (∀ u : V, Sum.inl u ∉ S) := by
  classical
  by_cases hl : ∃ u : V, Sum.inl u ∈ S
  · left
    intro v hv
    obtain ⟨u,hu⟩ := hl
    exact hx (ggcfull_graph_glue_connected_set_crosses_root H K x r S hS u v hu hv)
  · right
    intro u hu
    exact hl ⟨u,hu⟩

private theorem ggcfull_graph_glue_left_only_connected_iff
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (S : Set (V ⊕ {w : W // w ≠ r}))
    (honly : ∀ v : {w : W // w ≠ r}, Sum.inr v ∉ S) :
    ((graph_glue_at_root H K x r).induce S).Connected ↔
      (H.induce {u | Sum.inl u ∈ S}).Connected := by
  let L : Set V := {u | Sum.inl u ∈ S}
  let f : L → S := fun a => ⟨Sum.inl a.val,a.property⟩
  have hinj : Function.Injective f := by
    intro a b heq
    apply Subtype.ext
    have hval := congrArg Subtype.val heq
    exact Sum.inl.inj hval
  have hsurj : Function.Surjective f := by
    intro ⟨z,hz⟩
    cases z with
    | inl a => exact ⟨⟨a,hz⟩,rfl⟩
    | inr b => exact (honly b hz).elim
  let e : H.induce L ≃g (graph_glue_at_root H K x r).induce S :=
    { toEquiv := Equiv.ofBijective f ⟨hinj,hsurj⟩
      map_rel_iff' := by
        intro a b
        change (graph_glue_at_root H K x r).Adj (Sum.inl a.val) (Sum.inl b.val) ↔ H.Adj a.val b.val
        simp [graph_glue_at_root, SimpleGraph.fromRel_adj, H.adj_comm]
        intro h
        exact H.ne_of_adj h }
  exact e.connected_iff.symm

private theorem ggcfull_graph_glue_right_only_connected_iff
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (S : Set (V ⊕ {w : W // w ≠ r}))
    (honly : ∀ u : V, Sum.inl u ∉ S) :
    ((graph_glue_at_root H K x r).induce S).Connected ↔
      (K.induce {w | ggcfull_graph_glue_right_vertex x r w ∈ S}).Connected := by
  let R : Set W := {w | ggcfull_graph_glue_right_vertex x r w ∈ S}
  let f : R → S := fun a => ⟨ggcfull_graph_glue_right_vertex x r a.val,a.property⟩
  have hinj : Function.Injective f := by
    intro a b heq
    apply Subtype.ext
    have hval := congrArg Subtype.val heq
    exact ggcfull_glue_right_vertex_injective x r hval
  have hsurj : Function.Surjective f := by
    intro ⟨z,hz⟩
    cases z with
    | inl a => exact (honly a hz).elim
    | inr b =>
      have hb : b.val ∈ R := by simpa [R,ggcfull_graph_glue_right_vertex,b.property] using hz
      refine ⟨⟨b.val,hb⟩,?_⟩
      apply Subtype.ext
      simp [f,ggcfull_graph_glue_right_vertex,b.property]
  let e : K.induce R ≃g (graph_glue_at_root H K x r).induce S :=
    { toEquiv := Equiv.ofBijective f ⟨hinj,hsurj⟩
      map_rel_iff' := by
        intro a b
        have ha : a.val ≠ r := by
          intro heq
          have hh := a.property
          simp [R,ggcfull_graph_glue_right_vertex,heq] at hh
          exact honly x hh
        have hb : b.val ≠ r := by
          intro heq
          have hh := b.property
          simp [R,ggcfull_graph_glue_right_vertex,heq] at hh
          exact honly x hh
        change (graph_glue_at_root H K x r).Adj
          (ggcfull_graph_glue_right_vertex x r a.val) (ggcfull_graph_glue_right_vertex x r b.val) ↔ K.Adj a.val b.val
        simp [ggcfull_graph_glue_right_vertex,ha,hb,graph_glue_at_root,
          SimpleGraph.fromRel_adj,K.adj_comm]
        intro h
        exact K.ne_of_adj h }
  exact e.connected_iff.symm

private theorem ggcfull_glue_right_projection_empty_of_left_only
    {V W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W]
    (x : V) (r : W) (S : Finset (V ⊕ {w : W // w ≠ r}))
    (hx : Sum.inl x ∉ S) (honly : ∀ v : {w : W // w ≠ r}, Sum.inr v ∉ S) :
    ggcfull_glue_right_finset x r S = ∅ := by
  classical
  ext w
  simp only [ggcfull_mem_glue_right_finset,Finset.notMem_empty,iff_false]
  by_cases h : w=r
  · subst w; simpa [ggcfull_graph_glue_right_vertex] using hx
  · simpa [ggcfull_graph_glue_right_vertex,h] using honly ⟨w,h⟩

private theorem ggcfull_glue_left_projection_empty_of_right_only
    {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (r : W) (S : Finset (V ⊕ {w : W // w ≠ r}))
    (honly : ∀ u : V, Sum.inl u ∉ S) : ggcfull_glue_left_finset r S = ∅ := by
  classical
  ext v
  simp [honly v]

private theorem ggcfull_glue_left_only_roundtrip
    {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (x : V) (r : W) (L : Finset V) :
    ggcfull_glue_left_finset r (ggcfull_glue_combine_finsets x r L ∅) = L := by
  classical
  ext v
  simp [ggcfull_glue_combine_finsets]

private theorem ggcfull_glue_right_only_roundtrip
    {V W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W]
    (x : V) (r : W) (R : Finset W) :
    ggcfull_glue_right_finset x r (ggcfull_glue_combine_finsets x r ∅ R) = R := by
  classical
  ext w
  simp only [ggcfull_mem_glue_right_finset,ggcfull_glue_combine_finsets,Finset.image_empty,
    Finset.empty_union,Finset.mem_image]
  constructor
  · rintro ⟨v,hv,heq⟩
    have eq := ggcfull_glue_right_vertex_injective x r heq
    rwa [eq] at hv
  · intro hw
    exact ⟨w,hw,rfl⟩

private theorem ggcfull_coe_glue_left_finset {V W : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq W] (r : W) (S : Finset (V ⊕ {w : W // w ≠ r})) :
    (ggcfull_glue_left_finset r S : Set V) =
      {u | Sum.inl u ∈ (S : Set (V ⊕ {w : W // w ≠ r}))} := by
  ext u
  simp

private theorem ggcfull_coe_glue_right_finset {V W : Type*} [Fintype W] [DecidableEq V]
    [DecidableEq W] (x : V) (r : W) (S : Finset (V ⊕ {w : W // w ≠ r})) :
    (ggcfull_glue_right_finset x r S : Set W) =
      {w | ggcfull_graph_glue_right_vertex x r w ∈ (S : Set (V ⊕ {w : W // w ≠ r}))} := by
  ext w
  simp

open Classical in
private theorem ggcfull_graph_glue_left_avoiding_count
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) :
    ((Finset.univ.filter (fun S : Finset (V ⊕ {w : W // w ≠ r}) =>
      Sum.inl x ∉ S ∧ ((graph_glue_at_root H K x r).induce (S : Set _)).Connected ∧
        ∀ v : {w : W // w ≠ r}, Sum.inr v ∉ S)).card) =
    ((Finset.univ.filter (fun L : Finset V => x ∉ L ∧ (H.induce (L : Set _)).Connected)).card) := by
  classical
  apply Finset.card_bij' (fun S _ => ggcfull_glue_left_finset r S)
    (fun L _ => ggcfull_glue_combine_finsets x r L ∅)
  · intro S hS
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hS ⊢
    constructor
    · simpa using hS.1
    · rw [ggcfull_coe_glue_left_finset]
      exact (ggcfull_graph_glue_left_only_connected_iff H K x r S hS.2.2).mp hS.2.1
  · intro L hL
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hL ⊢
    let S := ggcfull_glue_combine_finsets x r L ∅
    have honly : ∀ v : {w : W // w ≠ r}, Sum.inr v ∉ S := by
      intro v
      simp [S,ggcfull_glue_combine_finsets]
    have hx : Sum.inl x ∉ S := by
      simpa [S,ggcfull_glue_combine_finsets] using hL.1
    have hc : ((graph_glue_at_root H K x r).induce (S : Set _)).Connected := by
      apply (ggcfull_graph_glue_left_only_connected_iff H K x r S honly).mpr
      rw [← ggcfull_coe_glue_left_finset]
      dsimp [S]
      rw [ggcfull_glue_left_only_roundtrip]
      exact hL.2
    exact ⟨hx,hc,honly⟩
  · intro S hS
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hS
    have hempty := ggcfull_glue_right_projection_empty_of_left_only x r S hS.1 hS.2.2
    rw [←hempty]
    exact ggcfull_glue_finsets_reconstruct x r S
  · intro L hL
    exact ggcfull_glue_left_only_roundtrip x r L

open Classical in
private theorem ggcfull_graph_glue_right_avoiding_count
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) :
    ((Finset.univ.filter (fun S : Finset (V ⊕ {w : W // w ≠ r}) =>
      Sum.inl x ∉ S ∧ ((graph_glue_at_root H K x r).induce (S : Set _)).Connected ∧
        ∀ u : V, Sum.inl u ∉ S)).card) =
    ((Finset.univ.filter (fun R : Finset W => r ∉ R ∧ (K.induce (R : Set _)).Connected)).card) := by
  classical
  apply Finset.card_bij' (fun S _ => ggcfull_glue_right_finset x r S)
    (fun R _ => ggcfull_glue_combine_finsets x r ∅ R)
  · intro S hS
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hS ⊢
    constructor
    · simpa [ggcfull_graph_glue_right_vertex] using hS.1
    · rw [ggcfull_coe_glue_right_finset]
      exact (ggcfull_graph_glue_right_only_connected_iff H K x r S hS.2.2).mp hS.2.1
  · intro R hR
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hR ⊢
    let S := ggcfull_glue_combine_finsets x r ∅ R
    have honly : ∀ u : V, Sum.inl u ∉ S := by
      intro u hu
      simp only [S,ggcfull_glue_combine_finsets,Finset.image_empty,Finset.empty_union,Finset.mem_image] at hu
      obtain ⟨w,hw,heq⟩ := hu
      by_cases h : w=r
      · subst w
        exact hR.1 hw
      · simp [ggcfull_graph_glue_right_vertex,h] at heq
    have hx : Sum.inl x ∉ S := honly x
    have hc : ((graph_glue_at_root H K x r).induce (S : Set _)).Connected := by
      apply (ggcfull_graph_glue_right_only_connected_iff H K x r S honly).mpr
      rw [← ggcfull_coe_glue_right_finset]
      dsimp [S]
      rw [ggcfull_glue_right_only_roundtrip]
      exact hR.2
    exact ⟨hx,hc,honly⟩
  · intro S hS
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hS
    have hempty := ggcfull_glue_left_projection_empty_of_right_only r S hS.2.2
    rw [←hempty]
    exact ggcfull_glue_finsets_reconstruct x r S
  · intro R hR
    exact ggcfull_glue_right_only_roundtrip x r R

open Classical in
private theorem ggcfull_graph_glue_avoiding_count_sum
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) :
    ((Finset.univ.filter (fun S : Finset (V ⊕ {w : W // w ≠ r}) =>
      Sum.inl x ∉ S ∧ ((graph_glue_at_root H K x r).induce (S : Set _)).Connected)).card) =
    ((Finset.univ.filter (fun L : Finset V => x ∉ L ∧ (H.induce (L : Set _)).Connected)).card) +
    ((Finset.univ.filter (fun R : Finset W => r ∉ R ∧ (K.induce (R : Set _)).Connected)).card) := by
  classical
  let A : Finset (Finset (V ⊕ {w : W // w ≠ r})) := Finset.univ.filter (fun S =>
    Sum.inl x ∉ S ∧ ((graph_glue_at_root H K x r).induce (S : Set _)).Connected)
  let AL : Finset (Finset (V ⊕ {w : W // w ≠ r})) := Finset.univ.filter (fun S =>
    Sum.inl x ∉ S ∧ ((graph_glue_at_root H K x r).induce (S : Set _)).Connected ∧
      ∀ v : {w : W // w ≠ r}, Sum.inr v ∉ S)
  let AR : Finset (Finset (V ⊕ {w : W // w ≠ r})) := Finset.univ.filter (fun S =>
    Sum.inl x ∉ S ∧ ((graph_glue_at_root H K x r).induce (S : Set _)).Connected ∧
      ∀ u : V, Sum.inl u ∉ S)
  let B : Finset (Finset V) := Finset.univ.filter (fun L => x ∉ L ∧ (H.induce (L : Set _)).Connected)
  let C : Finset (Finset W) := Finset.univ.filter (fun R => r ∉ R ∧ (K.induce (R : Set _)).Connected)
  have hdisj : Disjoint AL AR := by
    apply Finset.disjoint_left.mpr
    intro S hSL hSR
    simp only [AL,Finset.mem_filter,Finset.mem_univ,true_and] at hSL
    simp only [AR,Finset.mem_filter,Finset.mem_univ,true_and] at hSR
    obtain ⟨⟨z,hz⟩⟩ := hSL.2.1.nonempty
    cases z with
    | inl u => exact hSR.2.2 u hz
    | inr v => exact hSL.2.2 v hz
  have hunion : AL ∪ AR = A := by
    ext S
    simp only [Finset.mem_union]
    constructor
    · rintro (h | h)
      · simp only [AL,Finset.mem_filter,Finset.mem_univ,true_and] at h
        simpa [A] using And.intro h.1 h.2.1
      · simp only [AR,Finset.mem_filter,Finset.mem_univ,true_and] at h
        simpa [A] using And.intro h.1 h.2.1
    · intro h
      have hA : Sum.inl x ∉ S ∧ ((graph_glue_at_root H K x r).induce (S : Set _)).Connected := by
        simpa [A] using h
      rcases ggcfull_graph_glue_root_avoiding_set_one_side H K x r S hA.2 hA.1 with hleft | hright
      · left; simpa [AL] using And.intro hA.1 (And.intro hA.2 hleft)
      · right; simpa [AR] using And.intro hA.1 (And.intro hA.2 hright)
  have hleft : AL.card = B.card := by
    simpa [AL,B] using ggcfull_graph_glue_left_avoiding_count H K x r
  have hright : AR.card = C.card := by
    simpa [AR,C] using ggcfull_graph_glue_right_avoiding_count H K x r
  have hcount : A.card = B.card + C.card := by
    rw [←hunion,Finset.card_union_of_disjoint hdisj,hleft,hright]
  simpa [A,B,C] using hcount

open Classical in
private theorem ggcfull_graph_connected_count_split_root
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) :
    connected_vertex_subset_count G = connected_vertex_subset_count_through G v +
      ((Finset.univ.filter (fun S : Finset V => v ∉ S ∧ (G.induce (S : Set _)).Connected)).card) := by
  classical
  let T : Finset (Finset V) := Finset.univ.filter (fun S => (G.induce (S : Set _)).Connected)
  have h := Finset.card_filter_add_card_filter_not (s:=T) (fun S => v∈S)
  have hyes : (T.filter (fun S => v∈S)).card = connected_vertex_subset_count_through G v := by
    unfold connected_vertex_subset_count_through
    apply congrArg Finset.card
    ext S
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  have hno : (T.filter (fun S => v∉S)).card =
      (Finset.univ.filter (fun S : Finset V => v ∉ S ∧ (G.induce (S : Set _)).Connected)).card := by
    apply congrArg Finset.card
    ext S
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  have htotal : T.card = connected_vertex_subset_count G := by
    unfold connected_vertex_subset_count
    apply congrArg Finset.card
    ext S
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hyes,hno,htotal] at h
  exact h.symm

theorem graph_glue_connected_induced_count {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) :
    (connected_vertex_subset_count (graph_glue_at_root H K x r) : ℤ) =
      (connected_vertex_subset_count H : ℤ) + (connected_vertex_subset_count K : ℤ) - 1 +
      ((connected_vertex_subset_count_through H x : ℤ)-1) *
        ((connected_vertex_subset_count_through K r : ℤ)-1) := by
  classical
  have hG := ggcfull_graph_connected_count_split_root (graph_glue_at_root H K x r) (Sum.inl x)
  have hH := ggcfull_graph_connected_count_split_root H x
  have hK := ggcfull_graph_connected_count_split_root K r
  have hA := ggcfull_graph_glue_avoiding_count_sum H K x r
  have hP := ggcfull_graph_glue_rooted_count_product H K x r
  have hGz := congrArg (fun n : ℕ => (n : ℤ)) hG
  have hHz := congrArg (fun n : ℕ => (n : ℤ)) hH
  have hKz := congrArg (fun n : ℕ => (n : ℤ)) hK
  have hAz := congrArg (fun n : ℕ => (n : ℤ)) hA
  have hPz := congrArg (fun n : ℕ => (n : ℤ)) hP
  push_cast at hGz hHz hKz hAz hPz
  nlinarith only [hGz,hHz,hKz,hAz,hPz]

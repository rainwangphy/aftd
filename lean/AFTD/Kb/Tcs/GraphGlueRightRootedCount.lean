import AFTD.Prelude
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# graph_glue_right_rooted_count

Topic: graphs   Node: b761310fd14c

Provenance: helper lemma. Right-root count for one-vertex graph gluing.

For H and K glued at x and r, with z distinct from r, the connected-set count through z in K is h(K,z)+N(K)_{r,z}(h(H,x)-1), as an integer identity.
-/

private theorem ggright_graph_walk_stays_in_closed_region
    {V : Type*} (G : SimpleGraph V) (A : V → Prop)
    (closed : ∀ u v, G.Adj u v → A u → A v) :
    ∀ {u v : V} (p : G.Walk u v), A u → A v := by
  intro u v p
  induction p with
  | nil => exact id
  | @cons u v w huv p ih =>
      intro hu
      exact ih (closed u v huv hu)

private theorem ggright_graph_glue_connected_set_crosses_root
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
  have hh := ggright_graph_walk_stays_in_closed_region _ A hclosed p ⟨u,rfl⟩
  simp [A] at hh

private theorem ggright_graph_walk_maps_to_reachable_of_adj_or_eq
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

private theorem ggright_graph_glue_left_projection_connected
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
  have hh := ggright_graph_walk_maps_to_reachable_of_adj_or_eq _ _ F hf p
  exact hh

private theorem ggright_graph_glue_right_projection_connected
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
    have hh := ggright_graph_walk_maps_to_reachable_of_adj_or_eq _ _ F hf p
    exact hh

private def ggright_graph_glue_left_hom {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) :
    H →g graph_glue_at_root H K x r where
  toFun := Sum.inl
  map_rel' := by
    intro a b hab
    simp [graph_glue_at_root, SimpleGraph.fromRel_adj, H.ne_of_adj hab, hab]

private def ggright_graph_glue_right_vertex {V W : Type*} [DecidableEq W]
    (x : V) (r w : W) : V ⊕ {z : W // z ≠ r} :=
  if h : w = r then Sum.inl x else Sum.inr ⟨w,h⟩

private def ggright_graph_glue_right_hom {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) :
    K →g graph_glue_at_root H K x r where
  toFun := ggright_graph_glue_right_vertex x r
  map_rel' := by
    intro a b hab
    by_cases ha : a=r <;> by_cases hb : b=r
    · subst a; subst b; exact (K.irrefl hab).elim
    · subst a
      simp [ggright_graph_glue_right_vertex, hb, graph_glue_at_root, SimpleGraph.fromRel_adj, hab]
    · subst b
      simp [ggright_graph_glue_right_vertex, ha, graph_glue_at_root, SimpleGraph.fromRel_adj, hab]
    · simp [ggright_graph_glue_right_vertex, ha, hb, graph_glue_at_root, SimpleGraph.fromRel_adj,
        K.ne_of_adj hab, hab]

private theorem ggright_graph_glue_connected_of_connected_projections
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (S : Set (V ⊕ {w : W // w ≠ r})) (hx : Sum.inl x ∈ S)
    (hL : (H.induce {u | Sum.inl u ∈ S}).Connected)
    (hR : (K.induce {w | ggright_graph_glue_right_vertex x r w ∈ S}).Connected) :
    ((graph_glue_at_root H K x r).induce S).Connected := by
  let L : Set V := {u | Sum.inl u ∈ S}
  let R : Set W := {w | ggright_graph_glue_right_vertex x r w ∈ S}
  have hLmap : Set.MapsTo (ggright_graph_glue_left_hom H K x r) L S := by
    intro a ha
    exact ha
  have hRmap : Set.MapsTo (ggright_graph_glue_right_hom H K x r) R S := by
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
      (SimpleGraph.induceHom (ggright_graph_glue_left_hom H K x r) hLmap)
    exact reach
  | inr v =>
    have hr : r∈R := by
      simpa [R,ggright_graph_glue_right_vertex] using hx
    have hv : v.val∈R := by
      simpa [R,ggright_graph_glue_right_vertex,v.property] using hz
    have reach := (hR.preconnected ⟨r,hr⟩ ⟨v.val,hv⟩).map
      (SimpleGraph.induceHom (ggright_graph_glue_right_hom H K x r) hRmap)
    simpa [SimpleGraph.induceHom,Set.MapsTo.restrict,Subtype.map,ggright_graph_glue_right_hom,
      ggright_graph_glue_right_vertex,v.property] using reach

private theorem ggright_graph_glue_right_projection_set
    {V W : Type*} [DecidableEq W]
    (x : V) (r : W) (S : Set (V ⊕ {w : W // w ≠ r})) :
    {w | ggright_graph_glue_right_vertex x r w ∈ S} =
      {w | (w=r ∧ Sum.inl x∈S) ∨
        ∃ v : {w : W // w ≠ r}, v.val=w ∧ Sum.inr v∈S} := by
  ext w
  simp only [Set.mem_setOf_eq]
  by_cases h : w=r
  · subst w
    simp [ggright_graph_glue_right_vertex]
  · simp only [ggright_graph_glue_right_vertex, dif_neg h]
    constructor
    · intro hw
      exact Or.inr ⟨⟨w,h⟩,rfl,hw⟩
    · intro hw
      rcases hw with ⟨heq,_⟩ | ⟨v,heq,hv⟩
      · exact (h heq).elim
      · subst w
        simpa using hv

private theorem ggright_graph_glue_rooted_set_connected_iff
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (S : Set (V ⊕ {w : W // w ≠ r})) (hx : Sum.inl x ∈ S) :
    ((graph_glue_at_root H K x r).induce S).Connected ↔
      (H.induce {u | Sum.inl u ∈ S}).Connected ∧
      (K.induce {w | ggright_graph_glue_right_vertex x r w ∈ S}).Connected := by
  constructor
  · intro hS
    constructor
    · exact ggright_graph_glue_left_projection_connected H K x r S hx hS
    · rw [ggright_graph_glue_right_projection_set]
      exact ggright_graph_glue_right_projection_connected H K x r S hx hS
  · rintro ⟨hL,hR⟩
    exact ggright_graph_glue_connected_of_connected_projections H K x r S hx hL hR

private noncomputable def ggright_glue_left_finset {V W : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq W] (r : W) (S : Finset (V ⊕ {w : W // w ≠ r})) : Finset V := by
  classical exact Finset.univ.filter (fun v => Sum.inl v ∈ S)

private noncomputable def ggright_glue_right_finset {V W : Type*} [Fintype W] [DecidableEq V]
    [DecidableEq W] (x : V) (r : W)
    (S : Finset (V ⊕ {w : W // w ≠ r})) : Finset W := by
  classical exact Finset.univ.filter (fun w => ggright_graph_glue_right_vertex x r w ∈ S)

private noncomputable def ggright_glue_combine_finsets {V W : Type*} [DecidableEq V] [DecidableEq W]
    (x : V) (r : W) (L : Finset V) (R : Finset W) :
    Finset (V ⊕ {w : W // w ≠ r}) := by
  classical exact (L.image Sum.inl) ∪ (R.image (ggright_graph_glue_right_vertex x r))

@[simp] private theorem ggright_mem_glue_left_finset {V W : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq W] (r : W) (S : Finset (V ⊕ {w : W // w ≠ r})) (v : V) :
    v ∈ ggright_glue_left_finset r S ↔ Sum.inl v ∈ S := by
  classical simp [ggright_glue_left_finset]

@[simp] private theorem ggright_mem_glue_right_finset {V W : Type*} [Fintype W] [DecidableEq V]
    [DecidableEq W] (x : V) (r : W)
    (S : Finset (V ⊕ {w : W // w ≠ r})) (w : W) :
    w ∈ ggright_glue_right_finset x r S ↔ ggright_graph_glue_right_vertex x r w ∈ S := by
  classical simp [ggright_glue_right_finset]

private theorem ggright_glue_right_vertex_injective {V W : Type*} [DecidableEq W]
    (x : V) (r : W) : Function.Injective (ggright_graph_glue_right_vertex x r) := by
  intro a b eq
  by_cases ha : a=r <;> by_cases hb : b=r
  · exact ha.trans hb.symm
  · simp [ggright_graph_glue_right_vertex, ha, hb] at eq
  · simp [ggright_graph_glue_right_vertex, ha, hb] at eq
  · simpa [ggright_graph_glue_right_vertex, ha, hb] using eq

private theorem ggright_glue_finsets_reconstruct {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (x : V) (r : W)
    (S : Finset (V ⊕ {w : W // w ≠ r})) :
    ggright_glue_combine_finsets x r (ggright_glue_left_finset r S) (ggright_glue_right_finset x r S) = S := by
  classical
  ext z
  simp only [ggright_glue_combine_finsets, Finset.mem_union, Finset.mem_image,
    ggright_mem_glue_left_finset, ggright_mem_glue_right_finset]
  constructor
  · rintro (⟨a,ha,rfl⟩ | ⟨w,hw,rfl⟩) <;> assumption
  · intro hz
    cases z with
    | inl v => exact Or.inl ⟨v,hz,rfl⟩
    | inr v =>
      right
      refine ⟨v.val,?_,?_⟩
      · simpa [ggright_graph_glue_right_vertex,v.property] using hz
      · simp [ggright_graph_glue_right_vertex,v.property]

private theorem ggright_glue_left_combine {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (x : V) (r : W) (L : Finset V) (R : Finset W) (hx : x∈L) :
    ggright_glue_left_finset r (ggright_glue_combine_finsets x r L R) = L := by
  classical
  ext v
  rw [ggright_mem_glue_left_finset]
  simp only [ggright_glue_combine_finsets, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨a,ha,heq⟩ | ⟨w,hw,heq⟩)
    · cases heq
      exact ha
    · by_cases h : w=r
      · subst w
        simp [ggright_graph_glue_right_vertex] at heq
        subst v
        exact hx
      · simp [ggright_graph_glue_right_vertex,h] at heq
  · intro hv
    exact Or.inl ⟨v,hv,rfl⟩

private theorem ggright_glue_right_combine {V W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W]
    (x : V) (r : W) (L : Finset V) (R : Finset W) (hr : r∈R) :
    ggright_glue_right_finset x r (ggright_glue_combine_finsets x r L R) = R := by
  classical
  ext w
  rw [ggright_mem_glue_right_finset]
  simp only [ggright_glue_combine_finsets, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨a,ha,heq⟩ | ⟨b,hb,heq⟩)
    · by_cases h : w=r
      · subst w; exact hr
      · simp [ggright_graph_glue_right_vertex,h] at heq
    · have eq : b=w := ggright_glue_right_vertex_injective x r heq
      rwa [eq] at hb
  · intro hw
    exact Or.inr ⟨w,hw,rfl⟩

private theorem ggright_glue_rooted_finset_connected_iff
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (S : Finset (V ⊕ {w : W // w ≠ r})) (hx : Sum.inl x ∈ S) :
    ((graph_glue_at_root H K x r).induce (S : Set _)).Connected ↔
      (H.induce (ggright_glue_left_finset r S : Set V)).Connected ∧
      (K.induce (ggright_glue_right_finset x r S : Set W)).Connected := by
  have hL : (ggright_glue_left_finset r S : Set V) = {u | Sum.inl u ∈ (S : Set (V ⊕ {w : W // w ≠ r}))} := by
    ext u; simp
  have hR : (ggright_glue_right_finset x r S : Set W) =
      {w | ggright_graph_glue_right_vertex x r w ∈ (S : Set _)} := by
    ext w; simp
  rw [hL,hR]
  exact ggright_graph_glue_rooted_set_connected_iff H K x r (S : Set _) hx

private theorem ggright_graph_glue_right_only_connected_iff
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (S : Set (V ⊕ {w : W // w ≠ r}))
    (honly : ∀ u : V, Sum.inl u ∉ S) :
    ((graph_glue_at_root H K x r).induce S).Connected ↔
      (K.induce {w | ggright_graph_glue_right_vertex x r w ∈ S}).Connected := by
  let R : Set W := {w | ggright_graph_glue_right_vertex x r w ∈ S}
  let f : R → S := fun a => ⟨ggright_graph_glue_right_vertex x r a.val,a.property⟩
  have hinj : Function.Injective f := by
    intro a b heq
    apply Subtype.ext
    have hval := congrArg Subtype.val heq
    exact ggright_glue_right_vertex_injective x r hval
  have hsurj : Function.Surjective f := by
    intro ⟨z,hz⟩
    cases z with
    | inl a => exact (honly a hz).elim
    | inr b =>
      have hb : b.val ∈ R := by simpa [R,ggright_graph_glue_right_vertex,b.property] using hz
      refine ⟨⟨b.val,hb⟩,?_⟩
      apply Subtype.ext
      simp [f,ggright_graph_glue_right_vertex,b.property]
  let e : K.induce R ≃g (graph_glue_at_root H K x r).induce S :=
    { toEquiv := Equiv.ofBijective f ⟨hinj,hsurj⟩
      map_rel_iff' := by
        intro a b
        have ha : a.val ≠ r := by
          intro heq
          have hh := a.property
          simp [R,ggright_graph_glue_right_vertex,heq] at hh
          exact honly x hh
        have hb : b.val ≠ r := by
          intro heq
          have hh := b.property
          simp [R,ggright_graph_glue_right_vertex,heq] at hh
          exact honly x hh
        change (graph_glue_at_root H K x r).Adj
          (ggright_graph_glue_right_vertex x r a.val) (ggright_graph_glue_right_vertex x r b.val) ↔ K.Adj a.val b.val
        simp [ggright_graph_glue_right_vertex,ha,hb,graph_glue_at_root,
          SimpleGraph.fromRel_adj,K.adj_comm]
        intro h
        exact K.ne_of_adj h }
  exact e.connected_iff.symm

private theorem ggright_glue_left_projection_empty_of_right_only
    {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (r : W) (S : Finset (V ⊕ {w : W // w ≠ r}))
    (honly : ∀ u : V, Sum.inl u ∉ S) : ggright_glue_left_finset r S = ∅ := by
  classical
  ext v
  simp [honly v]

private theorem ggright_glue_right_only_roundtrip
    {V W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W]
    (x : V) (r : W) (R : Finset W) :
    ggright_glue_right_finset x r (ggright_glue_combine_finsets x r ∅ R) = R := by
  classical
  ext w
  simp only [ggright_mem_glue_right_finset,ggright_glue_combine_finsets,Finset.image_empty,
    Finset.empty_union,Finset.mem_image]
  constructor
  · rintro ⟨v,hv,heq⟩
    have eq := ggright_glue_right_vertex_injective x r heq
    rwa [eq] at hv
  · intro hw
    exact ⟨w,hw,rfl⟩

private theorem ggright_coe_glue_right_finset {V W : Type*} [Fintype W] [DecidableEq V]
    [DecidableEq W] (x : V) (r : W) (S : Finset (V ⊕ {w : W // w ≠ r})) :
    (ggright_glue_right_finset x r S : Set W) =
      {w | ggright_graph_glue_right_vertex x r w ∈ (S : Set (V ⊕ {w : W // w ≠ r}))} := by
  ext w
  simp

open Classical in
private theorem ggright_graph_through_count_split_through_two
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (y x : V) :
    connected_vertex_subset_count_through G y = connected_vertex_subset_count_through_two G y x +
      ((Finset.univ.filter (fun S : Finset V => y∈S ∧ x∉S ∧ (G.induce (S : Set _)).Connected)).card) := by
  classical
  let T : Finset (Finset V) := Finset.univ.filter (fun S => y∈S ∧ (G.induce (S : Set _)).Connected)
  have h := Finset.card_filter_add_card_filter_not (s:=T) (fun S => x∈S)
  have hyes : (T.filter (fun S => x∈S)).card = connected_vertex_subset_count_through_two G y x := by
    unfold connected_vertex_subset_count_through_two
    apply congrArg Finset.card
    ext S
    simp only [T,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  have hno : (T.filter (fun S => x∉S)).card =
      (Finset.univ.filter (fun S : Finset V => y∈S ∧ x∉S ∧ (G.induce (S : Set _)).Connected)).card := by
    apply congrArg Finset.card
    ext S
    simp only [T,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  have htotal : T.card = connected_vertex_subset_count_through G y := by
    unfold connected_vertex_subset_count_through
    apply congrArg Finset.card
    ext S
    simp only [T,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [hyes,hno,htotal] at h
  exact h.symm

private theorem ggright_graph_glue_rooted_pair_count_work
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x y : V) (r z : W) (hz : z ≠ r) :
    connected_vertex_subset_count_through_two (graph_glue_at_root H K x r)
      (Sum.inl y) (Sum.inr ⟨z,hz⟩) =
    connected_vertex_subset_count_through_two H y x *
      connected_vertex_subset_count_through_two K r z := by
  classical
  let A : Finset (Finset (V ⊕ {w : W // w ≠ r})) := Finset.univ.filter (fun S =>
    Sum.inl y ∈ S ∧ Sum.inr ⟨z,hz⟩ ∈ S ∧
      ((graph_glue_at_root H K x r).induce (S : Set _)).Connected)
  let B : Finset (Finset V) := Finset.univ.filter (fun S => y∈S ∧ x∈S ∧ (H.induce (S : Set _)).Connected)
  let C : Finset (Finset W) := Finset.univ.filter (fun S => r∈S ∧ z∈S ∧ (K.induce (S : Set _)).Connected)
  have eqA : connected_vertex_subset_count_through_two (graph_glue_at_root H K x r)
      (Sum.inl y) (Sum.inr ⟨z,hz⟩) = A.card := by
    unfold connected_vertex_subset_count_through_two A
    congr 1
    ext S
    simp
  have eqB : connected_vertex_subset_count_through_two H y x = B.card := by
    unfold connected_vertex_subset_count_through_two B
    congr 1
    ext S
    simp
  have eqC : connected_vertex_subset_count_through_two K r z = C.card := by
    unfold connected_vertex_subset_count_through_two C
    congr 1
    ext S
    simp
  rw [eqA,eqB,eqC, ← Finset.card_product]
  apply Finset.card_bij' (fun S _ => (ggright_glue_left_finset r S,ggright_glue_right_finset x r S))
    (fun p _ => ggright_glue_combine_finsets x r p.1 p.2)
  · intro S hS
    have hs : Sum.inl y ∈ S ∧ Sum.inr ⟨z,hz⟩ ∈ S ∧
        ((graph_glue_at_root H K x r).induce (S : Set _)).Connected := by simpa [A] using hS
    have hx : Sum.inl x ∈ S :=
      ggright_graph_glue_connected_set_crosses_root H K x r S hs.2.2 y ⟨z,hz⟩ hs.1 hs.2.1
    have hc := (ggright_glue_rooted_finset_connected_iff H K x r S hx).mp hs.2.2
    have hzS : z ∈ ggright_glue_right_finset x r S := by
      simpa [ggright_graph_glue_right_vertex,hz] using hs.2.1
    apply Finset.mem_product.mpr
    constructor
    · simp [B,hs.1,hx,hc.1]
    · simp [C,ggright_graph_glue_right_vertex,hx,hzS,hc.2]
  · intro p hp
    have hp' := Finset.mem_product.mp hp
    have hL : y∈p.1 ∧ x∈p.1 ∧ (H.induce (p.1 : Set _)).Connected := by simpa [B] using hp'.1
    have hR : r∈p.2 ∧ z∈p.2 ∧ (K.induce (p.2 : Set _)).Connected := by simpa [C] using hp'.2
    let S := ggright_glue_combine_finsets x r p.1 p.2
    have hx : Sum.inl x ∈ S := by simp [S,ggright_glue_combine_finsets,hL.2.1]
    have hy : Sum.inl y ∈ S := by simp [S,ggright_glue_combine_finsets,hL.1]
    have hzS : Sum.inr ⟨z,hz⟩ ∈ S := by
      simp only [S,ggright_glue_combine_finsets,Finset.mem_union,Finset.mem_image]
      right
      refine ⟨z,hR.2.1,?_⟩
      simp [ggright_graph_glue_right_vertex,hz]
    have hc : ((graph_glue_at_root H K x r).induce (S : Set _)).Connected := by
      apply (ggright_glue_rooted_finset_connected_iff H K x r S hx).mpr
      dsimp [S]
      rw [ggright_glue_left_combine x r p.1 p.2 hL.2.1,ggright_glue_right_combine x r p.1 p.2 hR.1]
      exact ⟨hL.2.2,hR.2.2⟩
    simpa [A,S] using And.intro hy (And.intro hzS hc)
  · intro S hS
    exact ggright_glue_finsets_reconstruct x r S
  · intro p hp
    have hp' := Finset.mem_product.mp hp
    have hL : x∈p.1 := (Finset.mem_filter.mp hp'.1).2.2.1
    have hR : r∈p.2 := (Finset.mem_filter.mp hp'.2).2.1
    apply Prod.ext
    · exact ggright_glue_left_combine x r p.1 p.2 hL
    · exact ggright_glue_right_combine x r p.1 p.2 hR

private theorem ggright_graph_connected_through_two_comm
    {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    connected_vertex_subset_count_through_two G u v = connected_vertex_subset_count_through_two G v u := by
  classical
  unfold connected_vertex_subset_count_through_two
  apply congrArg Finset.card
  ext S
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  tauto

private theorem ggright_graph_connected_through_two_same
    {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    connected_vertex_subset_count_through_two G u u = connected_vertex_subset_count_through G u := by
  classical
  unfold connected_vertex_subset_count_through_two connected_vertex_subset_count_through
  apply congrArg Finset.card
  ext S
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  tauto

open Classical in
private theorem ggright_graph_glue_right_root_avoiding_through_count
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r z : W) (hz : z ≠ r) :
    ((Finset.univ.filter (fun S : Finset (V ⊕ {w : W // w ≠ r}) =>
      Sum.inr ⟨z,hz⟩ ∈ S ∧ Sum.inl x ∉ S ∧
        ((graph_glue_at_root H K x r).induce (S : Set _)).Connected)).card) =
    ((Finset.univ.filter (fun R : Finset W =>
      z∈R ∧ r∉R ∧ (K.induce (R : Set _)).Connected)).card) := by
  classical
  apply Finset.card_bij' (fun S _ => ggright_glue_right_finset x r S)
    (fun R _ => ggright_glue_combine_finsets x r ∅ R)
  · intro S hS
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hS ⊢
    have honly : ∀ u : V, Sum.inl u ∉ S := by
      intro u hu
      exact hS.2.1 (ggright_graph_glue_connected_set_crosses_root H K x r S hS.2.2 u ⟨z,hz⟩ hu hS.1)
    constructor
    · simpa [ggright_graph_glue_right_vertex,hz] using hS.1
    constructor
    · simpa [ggright_graph_glue_right_vertex] using hS.2.1
    · rw [ggright_coe_glue_right_finset]
      exact (ggright_graph_glue_right_only_connected_iff H K x r S honly).mp hS.2.2
  · intro R hR
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hR ⊢
    let S := ggright_glue_combine_finsets x r ∅ R
    have honly : ∀ u : V, Sum.inl u ∉ S := by
      intro u hu
      simp only [S,ggright_glue_combine_finsets,Finset.image_empty,Finset.empty_union,Finset.mem_image] at hu
      obtain ⟨w,hw,heq⟩ := hu
      by_cases h : w=r
      · subst w; exact hR.2.1 hw
      · simp [ggright_graph_glue_right_vertex,h] at heq
    have hzS : Sum.inr ⟨z,hz⟩ ∈ S := by
      simp only [S,ggright_glue_combine_finsets,Finset.image_empty,Finset.empty_union,Finset.mem_image]
      refine ⟨z,hR.1,?_⟩
      simp [ggright_graph_glue_right_vertex,hz]
    have hx : Sum.inl x ∉ S := honly x
    have hc : ((graph_glue_at_root H K x r).induce (S : Set _)).Connected := by
      apply (ggright_graph_glue_right_only_connected_iff H K x r S honly).mpr
      rw [← ggright_coe_glue_right_finset]
      dsimp [S]
      rw [ggright_glue_right_only_roundtrip]
      exact hR.2.2
    exact ⟨hzS,hx,hc⟩
  · intro S hS
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hS
    have honly : ∀ u : V, Sum.inl u ∉ S := by
      intro u hu
      exact hS.2.1 (ggright_graph_glue_connected_set_crosses_root H K x r S hS.2.2 u ⟨z,hz⟩ hu hS.1)
    have hempty := ggright_glue_left_projection_empty_of_right_only r S honly
    rw [←hempty]
    exact ggright_glue_finsets_reconstruct x r S
  · intro R hR
    exact ggright_glue_right_only_roundtrip x r R

theorem graph_glue_right_rooted_count {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r z : W) (hz : z ≠ r) :
    (connected_vertex_subset_count_through (graph_glue_at_root H K x r) (Sum.inr ⟨z,hz⟩) : ℤ) =
      (connected_vertex_subset_count_through K z : ℤ) +
      (connected_vertex_subset_count_through_two K r z : ℤ) *
        ((connected_vertex_subset_count_through H x : ℤ)-1) := by
  classical
  have hG := ggright_graph_through_count_split_through_two (graph_glue_at_root H K x r) (Sum.inr ⟨z,hz⟩) (Sum.inl x)
  have hK := ggright_graph_through_count_split_through_two K z r
  have hA := ggright_graph_glue_right_root_avoiding_through_count H K x r z hz
  have hP := ggright_graph_glue_rooted_pair_count_work H K x x r z hz
  rw [ggright_graph_connected_through_two_comm (graph_glue_at_root H K x r) (Sum.inr ⟨z,hz⟩) (Sum.inl x)] at hG
  rw [ggright_graph_connected_through_two_comm K z r] at hK
  rw [ggright_graph_connected_through_two_same H x] at hP
  have hGz := congrArg (fun n : ℕ => (n : ℤ)) hG
  have hKz := congrArg (fun n : ℕ => (n : ℤ)) hK
  have hAz := congrArg (fun n : ℕ => (n : ℤ)) hA
  have hPz := congrArg (fun n : ℕ => (n : ℤ)) hP
  push_cast at hGz hKz hAz hPz
  nlinarith only [hGz,hKz,hAz,hPz]

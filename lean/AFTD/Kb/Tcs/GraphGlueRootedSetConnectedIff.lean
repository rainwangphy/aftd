import AFTD.Prelude
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.GraphGlueRightVertex
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# graph_glue_rooted_set_connected_iff

Topic: graphs   Node: 2a39487e55b0

Provenance: helper lemma. Connectivity structure of a one-root graph gluing, for arXiv:2612.00029, Conjecture 1.

A set containing the common root is connected in a one-root gluing if and only if its left and right projections are connected.
-/

private theorem ggriff_graph_walk_maps_to_reachable_of_adj_or_eq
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

private theorem ggriff_graph_glue_left_projection_connected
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
  have hh := ggriff_graph_walk_maps_to_reachable_of_adj_or_eq _ _ F hf p
  exact hh

private theorem ggriff_graph_glue_right_projection_connected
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
    have hh := ggriff_graph_walk_maps_to_reachable_of_adj_or_eq _ _ F hf p
    exact hh

private def ggriff_graph_glue_left_hom {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) :
    H →g graph_glue_at_root H K x r where
  toFun := Sum.inl
  map_rel' := by
    intro a b hab
    simp [graph_glue_at_root, SimpleGraph.fromRel_adj, H.ne_of_adj hab, hab]

private def ggriff_graph_glue_right_hom {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) :
    K →g graph_glue_at_root H K x r where
  toFun := graph_glue_right_vertex x r
  map_rel' := by
    intro a b hab
    by_cases ha : a=r <;> by_cases hb : b=r
    · subst a; subst b; exact (K.irrefl hab).elim
    · subst a
      simp [graph_glue_right_vertex, hb, graph_glue_at_root, SimpleGraph.fromRel_adj, hab]
    · subst b
      simp [graph_glue_right_vertex, ha, graph_glue_at_root, SimpleGraph.fromRel_adj, hab]
    · simp [graph_glue_right_vertex, ha, hb, graph_glue_at_root, SimpleGraph.fromRel_adj,
        K.ne_of_adj hab, hab]

private theorem ggriff_graph_glue_connected_of_connected_projections
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (S : Set (V ⊕ {w : W // w ≠ r})) (hx : Sum.inl x ∈ S)
    (hL : (H.induce {u | Sum.inl u ∈ S}).Connected)
    (hR : (K.induce {w | graph_glue_right_vertex x r w ∈ S}).Connected) :
    ((graph_glue_at_root H K x r).induce S).Connected := by
  let L : Set V := {u | Sum.inl u ∈ S}
  let R : Set W := {w | graph_glue_right_vertex x r w ∈ S}
  have hLmap : Set.MapsTo (ggriff_graph_glue_left_hom H K x r) L S := by
    intro a ha
    exact ha
  have hRmap : Set.MapsTo (ggriff_graph_glue_right_hom H K x r) R S := by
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
      (SimpleGraph.induceHom (ggriff_graph_glue_left_hom H K x r) hLmap)
    exact reach
  | inr v =>
    have hr : r∈R := by
      simpa [R,graph_glue_right_vertex] using hx
    have hv : v.val∈R := by
      simpa [R,graph_glue_right_vertex,v.property] using hz
    have reach := (hR.preconnected ⟨r,hr⟩ ⟨v.val,hv⟩).map
      (SimpleGraph.induceHom (ggriff_graph_glue_right_hom H K x r) hRmap)
    simpa [SimpleGraph.induceHom,Set.MapsTo.restrict,Subtype.map,ggriff_graph_glue_right_hom,
      graph_glue_right_vertex,v.property] using reach

private theorem ggriff_graph_glue_right_projection_set
    {V W : Type*} [DecidableEq W]
    (x : V) (r : W) (S : Set (V ⊕ {w : W // w ≠ r})) :
    {w | graph_glue_right_vertex x r w ∈ S} =
      {w | (w=r ∧ Sum.inl x∈S) ∨
        ∃ v : {w : W // w ≠ r}, v.val=w ∧ Sum.inr v∈S} := by
  ext w
  simp only [Set.mem_setOf_eq]
  by_cases h : w=r
  · subst w
    simp [graph_glue_right_vertex]
  · simp only [graph_glue_right_vertex, dif_neg h]
    constructor
    · intro hw
      exact Or.inr ⟨⟨w,h⟩,rfl,hw⟩
    · intro hw
      rcases hw with ⟨heq,_⟩ | ⟨v,heq,hv⟩
      · exact (h heq).elim
      · subst w
        simpa using hv

theorem graph_glue_rooted_set_connected_iff
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (S : Set (V ⊕ {w : W // w ≠ r})) (hx : Sum.inl x ∈ S) :
    ((graph_glue_at_root H K x r).induce S).Connected ↔
      (H.induce {u | Sum.inl u ∈ S}).Connected ∧
      (K.induce {w | graph_glue_right_vertex x r w ∈ S}).Connected := by
  constructor
  · intro hS
    constructor
    · exact ggriff_graph_glue_left_projection_connected H K x r S hx hS
    · rw [ggriff_graph_glue_right_projection_set]
      exact ggriff_graph_glue_right_projection_connected H K x r S hx hS
  · rintro ⟨hL,hR⟩
    exact ggriff_graph_glue_connected_of_connected_projections H K x r S hx hL hR

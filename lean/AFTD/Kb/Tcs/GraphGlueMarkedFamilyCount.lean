import AFTD.Prelude
import AFTD.Kb.Tcs.GraphGlueRootedCount
import AFTD.Kb.Tcs.GraphGlueRootedSetConnectedIff
import AFTD.Kb.Tcs.GraphGlueConnectedSetCrossesRoot
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.GraphGlueRightVertex
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.G

/-!
# graph_glue_marked_family_count

Topic: graphs   Node: ba97cdcf5d10

Provenance: helper lemma. Branch reduction for arXiv:2612.00029, Conjecture 1, section 8.4. Core data independently enumerated in AFTD experiments 49543, 49544 and 49567.

For any condition forcing a nonempty left projection, attaching a rooted graph adds the old count through the attachment vertex multiplied by the attaching graph’s rooted excess.
-/

section
namespace CoreCut1491.Project
noncomputable def glue_left_finset {V W : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq W] (r : W) (S : Finset (V ⊕ {w : W // w ≠ r})) : Finset V := by
  classical exact Finset.univ.filter (fun v => Sum.inl v ∈ S)

noncomputable def glue_right_finset {V W : Type*} [Fintype W] [DecidableEq V]
    [DecidableEq W] (x : V) (r : W)
    (S : Finset (V ⊕ {w : W // w ≠ r})) : Finset W := by
  classical exact Finset.univ.filter (fun w => graph_glue_right_vertex x r w ∈ S)

noncomputable def glue_combine_finsets {V W : Type*} [DecidableEq V] [DecidableEq W]
    (x : V) (r : W) (L : Finset V) (R : Finset W) :
    Finset (V ⊕ {w : W // w ≠ r}) := by
  classical exact (L.image Sum.inl) ∪ (R.image (graph_glue_right_vertex x r))

@[simp] theorem mem_glue_left_finset {V W : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq W] (r : W) (S : Finset (V ⊕ {w : W // w ≠ r})) (v : V) :
    v ∈ glue_left_finset r S ↔ Sum.inl v ∈ S := by
  classical simp [glue_left_finset]

@[simp] theorem mem_glue_right_finset {V W : Type*} [Fintype W] [DecidableEq V]
    [DecidableEq W] (x : V) (r : W)
    (S : Finset (V ⊕ {w : W // w ≠ r})) (w : W) :
    w ∈ glue_right_finset x r S ↔ graph_glue_right_vertex x r w ∈ S := by
  classical simp [glue_right_finset]

theorem glue_right_vertex_injective {V W : Type*} [DecidableEq W]
    (x : V) (r : W) : Function.Injective (graph_glue_right_vertex x r) := by
  intro a b eq
  by_cases ha : a=r <;> by_cases hb : b=r
  · exact ha.trans hb.symm
  · simp [graph_glue_right_vertex, ha, hb] at eq
  · simp [graph_glue_right_vertex, ha, hb] at eq
  · simpa [graph_glue_right_vertex, ha, hb] using eq

theorem glue_finsets_reconstruct {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (x : V) (r : W)
    (S : Finset (V ⊕ {w : W // w ≠ r})) :
    glue_combine_finsets x r (glue_left_finset r S) (glue_right_finset x r S) = S := by
  classical
  ext z
  simp only [glue_combine_finsets, Finset.mem_union, Finset.mem_image,
    mem_glue_left_finset, mem_glue_right_finset]
  constructor
  · rintro (⟨a,ha,rfl⟩ | ⟨w,hw,rfl⟩) <;> assumption
  · intro hz
    cases z with
    | inl v => exact Or.inl ⟨v,hz,rfl⟩
    | inr v =>
      right
      refine ⟨v.val,?_,?_⟩
      · simpa [graph_glue_right_vertex,v.property] using hz
      · simp [graph_glue_right_vertex,v.property]

theorem glue_left_combine {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (x : V) (r : W) (L : Finset V) (R : Finset W) (hx : x∈L) :
    glue_left_finset r (glue_combine_finsets x r L R) = L := by
  classical
  ext v
  rw [mem_glue_left_finset]
  simp only [glue_combine_finsets, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨a,ha,heq⟩ | ⟨w,hw,heq⟩)
    · cases heq
      exact ha
    · by_cases h : w=r
      · subst w
        simp [graph_glue_right_vertex] at heq
        subst v
        exact hx
      · simp [graph_glue_right_vertex,h] at heq
  · intro hv
    exact Or.inl ⟨v,hv,rfl⟩

theorem glue_right_combine {V W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W]
    (x : V) (r : W) (L : Finset V) (R : Finset W) (hr : r∈R) :
    glue_right_finset x r (glue_combine_finsets x r L R) = R := by
  classical
  ext w
  rw [mem_glue_right_finset]
  simp only [glue_combine_finsets, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨a,ha,heq⟩ | ⟨b,hb,heq⟩)
    · by_cases h : w=r
      · subst w; exact hr
      · simp [graph_glue_right_vertex,h] at heq
    · have eq : b=w := glue_right_vertex_injective x r heq
      rwa [eq] at hb
  · intro hw
    exact Or.inr ⟨w,hw,rfl⟩

theorem glue_rooted_finset_connected_iff
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (S : Finset (V ⊕ {w : W // w ≠ r})) (hx : Sum.inl x ∈ S) :
    ((graph_glue_at_root H K x r).induce (S : Set _)).Connected ↔
      (H.induce (glue_left_finset r S : Set V)).Connected ∧
      (K.induce (glue_right_finset x r S : Set W)).Connected := by
  have hL : (glue_left_finset r S : Set V) = {u | Sum.inl u ∈ (S : Set (V ⊕ {w : W // w ≠ r}))} := by
    ext u; simp
  have hR : (glue_right_finset x r S : Set W) =
      {w | graph_glue_right_vertex x r w ∈ (S : Set _)} := by
    ext w; simp
  rw [hL,hR]
  exact graph_glue_rooted_set_connected_iff H K x r (S : Set _) hx

theorem graph_glue_left_only_connected_iff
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

theorem glue_right_projection_empty_of_left_only
    {V W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W]
    (x : V) (r : W) (S : Finset (V ⊕ {w : W // w ≠ r}))
    (hx : Sum.inl x ∉ S) (honly : ∀ v : {w : W // w ≠ r}, Sum.inr v ∉ S) :
    glue_right_finset x r S = ∅ := by
  classical
  ext w
  simp only [mem_glue_right_finset,Finset.notMem_empty,iff_false]
  by_cases h : w=r
  · subst w; simpa [graph_glue_right_vertex] using hx
  · simpa [graph_glue_right_vertex,h] using honly ⟨w,h⟩

theorem glue_left_only_roundtrip
    {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (x : V) (r : W) (L : Finset V) :
    glue_left_finset r (glue_combine_finsets x r L ∅) = L := by
  classical
  ext v
  simp [glue_combine_finsets]

theorem coe_glue_left_finset {V W : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq W] (r : W) (S : Finset (V ⊕ {w : W // w ≠ r})) :
    (glue_left_finset r S : Set V) =
      {u | Sum.inl u ∈ (S : Set (V ⊕ {w : W // w ≠ r}))} := by
  ext u
  simp

noncomputable def fam {V : Type*} [Fintype V] (G : SimpleGraph V) (P : Finset V → Prop) :
    Finset (Finset V) := by
  classical exact Finset.univ.filter (fun S => P S ∧ (G.induce (S:Set V)).Connected)

@[simp] theorem mem_fam {V : Type*} [Fintype V] (G : SimpleGraph V) (P : Finset V → Prop) (S : Finset V) :
    S∈fam G P ↔ P S ∧ (G.induce (S:Set V)).Connected := by classical simp [fam]

theorem split_fam {V : Type*} [Fintype V] (G : SimpleGraph V) (P : Finset V → Prop) (x : V) :
    (fam G P).card=(fam G (fun S => P S ∧ x∈S)).card+(fam G (fun S => P S ∧ x∉S)).card := by
  classical
  let A := fam G (fun S => P S ∧ x∈S)
  let B := fam G (fun S => P S ∧ x∉S)
  have he : fam G P=A ∪ B := by ext S; simp only [A,B,Finset.mem_union,mem_fam]; tauto
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro S h1 h2
    exact ((mem_fam _ _ _).1 h2).1.2 (((mem_fam _ _ _).1 h1).1.2)
  exact he ▸ Finset.card_union_of_disjoint hd

theorem root_part {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) (P : Finset V → Prop) :
    (fam (graph_glue_at_root H K x r) (fun S => P (glue_left_finset r S) ∧ Sum.inl x ∈ S)).card =
      (fam H (fun L => P L ∧ x∈L)).card * (fam K (fun R => r∈R)).card := by
  classical
  rw [←Finset.card_product]
  apply Finset.card_bij' (fun S _ => (glue_left_finset r S,glue_right_finset x r S))
    (fun t _ => glue_combine_finsets x r t.1 t.2)
  · intro S hS
    obtain ⟨⟨hP,hx⟩,hc⟩ := (mem_fam _ _ _).1 hS
    have h := (glue_rooted_finset_connected_iff H K x r S hx).1 hc
    exact Finset.mem_product.mpr ⟨(mem_fam _ _ _).2 ⟨⟨hP,(mem_glue_left_finset _ _ _).2 hx⟩,h.1⟩,
      (mem_fam _ _ _).2 ⟨by simpa [graph_glue_right_vertex] using hx,h.2⟩⟩
  · intro t ht
    obtain ⟨hL,hR⟩ := Finset.mem_product.mp ht
    obtain ⟨⟨hP,hx⟩,hcL⟩ := (mem_fam _ _ _).1 hL
    obtain ⟨hr,hcR⟩ := (mem_fam _ _ _).1 hR
    let S := glue_combine_finsets x r t.1 t.2
    have hx' : Sum.inl x∈S := by simp [S,glue_combine_finsets,hx]
    have hl := glue_left_combine x r t.1 t.2 hx
    have hrr := glue_right_combine x r t.1 t.2 hr
    apply (mem_fam _ _ _).2
    refine ⟨⟨by rwa [hl],hx'⟩,(glue_rooted_finset_connected_iff H K x r S hx').2 ?_⟩
    change (H.induce (glue_left_finset r (glue_combine_finsets x r t.1 t.2) : Set V)).Connected ∧
      (K.induce (glue_right_finset x r (glue_combine_finsets x r t.1 t.2) : Set W)).Connected
    rw [hl,hrr]
    exact ⟨hcL,hcR⟩
  · intro S _; exact glue_finsets_reconstruct x r S
  · intro t ht
    obtain ⟨hL,hR⟩ := Finset.mem_product.mp ht
    exact Prod.ext (glue_left_combine x r t.1 t.2 ((mem_fam _ _ _).1 hL).1.2)
      (glue_right_combine x r t.1 t.2 ((mem_fam _ _ _).1 hR).1)

theorem avoid_part {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) (P : Finset V → Prop)
    (hne : ∀ L, P L → L.Nonempty) :
    (fam (graph_glue_at_root H K x r) (fun S => P (glue_left_finset r S) ∧ Sum.inl x ∉ S)).card =
      (fam H (fun L => P L ∧ x∉L)).card := by
  classical
  apply Finset.card_bij' (fun S _ => glue_left_finset r S) (fun L _ => glue_combine_finsets x r L ∅)
  · intro S hS
    obtain ⟨⟨hP,hx⟩,hc⟩ := (mem_fam _ _ _).1 hS
    obtain ⟨y,hy⟩ := hne _ hP
    have onlyL : ∀ v : {w : W // w≠r}, Sum.inr v ∉ S := fun v hv =>
      hx (graph_glue_connected_set_crosses_root H K x r S hc y v ((mem_glue_left_finset _ _ _).1 hy) hv)
    apply (mem_fam _ _ _).2
    refine ⟨⟨hP,fun h => hx ((mem_glue_left_finset _ _ _).1 h)⟩,?_⟩
    rw [coe_glue_left_finset]
    exact (graph_glue_left_only_connected_iff H K x r S onlyL).1 hc
  · intro L hL
    obtain ⟨⟨hP,hx⟩,hc⟩ := (mem_fam _ _ _).1 hL
    let S := glue_combine_finsets x r L ∅
    have hro := glue_left_only_roundtrip (W:=W) x r L
    have onlyL : ∀v : {w : W // w≠r}, Sum.inr v ∉ S := by intro v; simp [S,glue_combine_finsets]
    apply (mem_fam _ _ _).2
    refine ⟨⟨by rwa [hro],by simpa [glue_combine_finsets] using hx⟩,?_⟩
    apply (graph_glue_left_only_connected_iff H K x r S onlyL).2
    rw [←coe_glue_left_finset,hro]
    exact hc
  · intro S hS
    obtain ⟨⟨hP,hx⟩,hc⟩ := (mem_fam _ _ _).1 hS
    obtain ⟨y,hy⟩ := hne _ hP
    have onlyL : ∀ v : {w : W // w≠r}, Sum.inr v ∉ S := fun v hv =>
      hx (graph_glue_connected_set_crosses_root H K x r S hc y v ((mem_glue_left_finset _ _ _).1 hy) hv)
    have hr := glue_right_projection_empty_of_left_only x r S hx onlyL
    rw [←hr]
    exact glue_finsets_reconstruct x r S
  · intro L _; exact glue_left_only_roundtrip x r L

theorem weighted_fam {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) (P : Finset V → Prop)
    (hne : ∀ L, P L → L.Nonempty) :
    ((fam (graph_glue_at_root H K x r) (fun S => P (glue_left_finset r S))).card : ℤ) =
      ((fam H P).card:ℤ) + ((fam H (fun L => P L ∧ x∈L)).card:ℤ) *
        ((connected_vertex_subset_count_through K r:ℤ)-1) := by
  have h1 := split_fam (graph_glue_at_root H K x r) (fun S => P (glue_left_finset r S)) (Sum.inl x)
  have h2 := split_fam H P x
  have h3 := root_part H K x r P
  have h4 := avoid_part H K x r P hne
  have hk : (fam K (fun R => r∈R)).card=connected_vertex_subset_count_through K r := by
    classical
    unfold fam connected_vertex_subset_count_through
    apply congrArg Finset.card
    ext S; simp
  rw [h3,h4,hk] at h1
  have he1 := congrArg (fun a : ℕ => (a:ℤ)) h1
  have he2 := congrArg (fun a : ℕ => (a:ℤ)) h2
  push_cast at he1 he2
  nlinarith only [he1,he2]
end CoreCut1491.Project
end

theorem graph_glue_marked_family_count {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) (P : Finset V → Prop)
    (hne : ∀ L, P L → L.Nonempty) :
    ((CoreCut1491.Project.fam (graph_glue_at_root H K x r) (fun S => P (CoreCut1491.Project.glue_left_finset r S))).card : ℤ) =
      ((CoreCut1491.Project.fam H P).card:ℤ) + ((CoreCut1491.Project.fam H (fun L => P L ∧ x∈L)).card:ℤ) *
        ((connected_vertex_subset_count_through K r:ℤ)-1) := by exact CoreCut1491.Project.weighted_fam H K x r P hne

import AFTD.Prelude
import AFTD.Kb.Tcs.CutMultirootCoreWithTerminalPaths
import AFTD.Kb.Tcs.TwoConnectedMarkedConnectedSetsEachOrderLowerBound
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.GraphGlueRootedCount
import AFTD.Kb.Tcs.GraphGlueRootedPairCount
import AFTD.Kb.Tcs.GraphGlueConnectedInducedCount
import AFTD.Kb.Tcs.GraphGlueRootedSetConnectedIff
import AFTD.Kb.Tcs.GraphGlueConnectedSetCrossesRoot
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwoPos
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.CutEndGadget
import AFTD.Kb.Tcs.GlueVertexCardAddOne
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughSet
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.CutAntipodalBlockPathReducesToIndexedChain
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo
import AFTD.Kb.Tcs.CutVertexCount
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughSetOfCard
import AFTD.Kb.Tcs.GraphGlueRightVertex
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.CutChainOneBeadConnectedSetFormula
import AFTD.Kb.Tcs.TwoConnectedMarkedConnectedSetBalancedGapBound
import AFTD.Kb.Tcs.CutChainGraph
import AFTD.Kb.Tcs.CslibURMStateExt
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.Vertices

/-!
# cut_multiroot_terminal_block_compression_arbitrary_exterior

Topic: graphs   Node: e2595ade7182

Provenance: helper lemma. Structural branch reduction for arXiv:2612.00029, Conjecture 1, sections 8.3–8.4.

A two-connected k-vertex core with at least two peripheral terminal arms and any rooted exterior dominating their individual terminal excesses can be compressed to the same exterior, one path, and a single larger terminal gadget. The new graph has the same order and exact cut count and strictly fewer connected induced sets.
-/

section
namespace CompressionGlue1491.Project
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
end CompressionGlue1491.Project
end

section
namespace CompressionGlue1491
open CycleCut1491
theorem left_cut {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x y : V) (r : W) (hy : y≠x) (hK : K.Connected) :
    Sum.inl y∈cuts (graph_glue_at_root H K x r) ↔ y∈cuts H := by
  have hx : Sum.inl x ∈ ({Sum.inl y}ᶜ : Set (V ⊕ {z : W // z≠r})) := by simp [Ne.symm hy]
  have h := graph_glue_rooted_set_connected_iff H K x r _ hx
  have hl : {v : V | Sum.inl v ∈ ({Sum.inl y}ᶜ : Set (V ⊕ {z : W // z≠r}))}={y}ᶜ := by ext; simp
  have hr : {v : W | graph_glue_right_vertex x r v ∈ ({Sum.inl y}ᶜ : Set (V ⊕ {z : W // z≠r}))}=Set.univ := by
    ext v; by_cases hh : v=r <;> simp [hh,graph_glue_right_vertex,Ne.symm hy]
  rw [hl,hr,full_iff] at h
  simpa [mem_cuts,hK] using not_congr h

theorem right_cut {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) (v : {w : W // w≠r}) (hH : H.Connected) :
    Sum.inr v∈cuts (graph_glue_at_root H K x r) ↔ v.val∈cuts K := by
  have hx : Sum.inl x ∈ ({Sum.inr v}ᶜ : Set (V ⊕ {z : W // z≠r})) := by simp
  have h := graph_glue_rooted_set_connected_iff H K x r _ hx
  have hl : {u : V | Sum.inl u ∈ ({Sum.inr v}ᶜ : Set (V ⊕ {z : W // z≠r}))}=Set.univ := by ext; simp
  have hr : {u : W | graph_glue_right_vertex x r u ∈ ({Sum.inr v}ᶜ : Set (V ⊕ {z : W // z≠r}))}={v.val}ᶜ := by
    ext u
    by_cases hh : u=r
    · subst u; simp [graph_glue_right_vertex,Ne.symm v.property]
    · simp [graph_glue_right_vertex,hh,Subtype.ext_iff]
  rw [hl,hr,full_iff] at h
  simpa [mem_cuts,hH] using not_congr h

theorem glue_new_cut {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (hu : ∃u:V,u≠x) (hv : ∃v:W,v≠r) :
    Sum.inl x∈cuts (graph_glue_at_root H K x r) := by
  rw [mem_cuts]
  intro hc
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  have hh := graph_glue_connected_set_crosses_root H K x r _ hc u ⟨v,hv⟩ (by simpa using hu) (by simp)
  simpa using hh

theorem glue_cut_formula {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (hH : H.Connected) (hK : K.Connected) (hu : ∃u:V,u≠x) (hv : ∃v:W,v≠r) :
    cut_vertex_count (graph_glue_at_root H K x r) =
      ((cuts H).erase x).card+((cuts K).erase r).card+1 := by
  classical
  let A := insert x ((cuts H).erase x)
  let B := Finset.univ.filter (fun v : {w : W // w≠r} => v.val∈cuts K)
  have he : cuts (graph_glue_at_root H K x r) = (A.map Function.Embedding.inl) ∪ (B.map Function.Embedding.inr) := by
    ext z
    cases z with
    | inl y =>
      have hh : (Sum.inl y : V ⊕ {w:W // w≠r}) ∉ B.map Function.Embedding.inr := by
        intro hh; obtain ⟨v,_,he⟩ := Finset.mem_map.mp hh; cases he
      rw [Finset.mem_union,show (Sum.inl y : V ⊕ {w:W // w≠r})∈A.map Function.Embedding.inl ↔ y∈A from Finset.mem_map' _]
      by_cases hy : y=x
      · subst y
        exact iff_of_true (glue_new_cut _ _ _ _ hu hv) (Or.inl (Finset.mem_insert_self _ _))
      · simpa [A,hh,hy] using left_cut H K x y r hy hK
    | inr v =>
      have hh : (Sum.inr v : V ⊕ {w:W // w≠r}) ∉ A.map Function.Embedding.inl := by
        intro hh; obtain ⟨u,_,he⟩ := Finset.mem_map.mp hh; cases he
      rw [Finset.mem_union,show (Sum.inr v : V ⊕ {w:W // w≠r})∈B.map Function.Embedding.inr ↔ v∈B from Finset.mem_map' _]
      simpa [B,hh] using right_cut H K x r v hH
  have hd : Disjoint (A.map (Function.Embedding.inl : V ↪ V ⊕ {w : W // w≠r})) (B.map Function.Embedding.inr) := by
    apply Finset.disjoint_left.mpr
    rintro z hz hz'
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨v,_,he⟩ := Finset.mem_map.mp hz'
    cases he
  have hB : B.card=((cuts K).erase r).card := by
    apply Finset.card_bij (fun v _ => v.val)
    · intro v hv; exact Finset.mem_erase.mpr ⟨v.property,(Finset.mem_filter.mp hv).2⟩
    · intro x hx y hy; exact Subtype.ext
    · intro v hv
      obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hv
      exact ⟨⟨v,hn⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩,rfl⟩
  change (cuts _).card=_
  rw [he,Finset.card_union_of_disjoint hd,Finset.card_map,Finset.card_map,hB]
  dsimp only [A]
  rw [Finset.card_insert_of_notMem (Finset.notMem_erase _ _)]
  omega
end CompressionGlue1491
end

section
namespace CompressionStar1491
open BipolarCut1491
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev closed (G : SimpleGraph V) (T : Finset V) := (G.induce (T:Set V)).Connected
noncomputable def layer (G : SimpleGraph V) (k : ℕ) : Finset (Finset V) := by
  classical exact Finset.univ.filter (fun T : Finset V => T.card=k ∧ closed G T)
@[simp] theorem mem_layer (G : SimpleGraph V) (k : ℕ) (T : Finset V) :
    T∈layer G k ↔ T.card=k ∧ closed G T := by classical simp [layer]

theorem layer_low (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V) (hc : G.Connected)
    (hdel : ∀v:V,(G.induce ({v}ᶜ : Set V)).Connected) (k : ℕ)
    (hk : 0 < k) (hlt : k < Fintype.card V) : Fintype.card V ≤ (layer G k).card := by
  classical
  let n := Fintype.card V
  let Y := layer G k
  have lower (v : V) : k ≤ (Y.filter (fun T => v∈T)).card := by
    have h := by_size G hn hc hdel {v} (Finset.singleton_nonempty _) (n-k) (by dsimp [n]; omega) (by dsimp [n]; omega)
    have he : Fintype.card V-(n-k)=k := by dsimp [n]; omega
    simp only [Finset.card_singleton,one_mul,he] at h
    have eq : connected_vertex_subset_count_through_set_of_card G {v} k=(Y.filter (fun T => v∈T)).card := by
      unfold connected_vertex_subset_count_through_set_of_card
      apply congrArg Finset.card
      ext T
      simp [Y,closed,and_assoc,and_comm,and_left_comm]
    rwa [eq] at h
  have tally (v : V) : (Y.filter (fun T => v∈T)).card=∑T∈Y,if v∈T then 1 else 0 := Finset.card_filter _ _
  have inner (T : Finset V) (hT : T∈Y) : (∑ v:V,if v∈T then 1 else 0)=k := by
    rw [←Finset.card_filter]
    have he : Finset.univ.filter (fun v:V => v∈T)=T := by ext; simp
    rw [he]; exact ((mem_layer _ _ _).1 hT).1
  have m := Finset.sum_le_sum (s:=Finset.univ) (fun (v:V) _ => lower v)
  simp only [Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul,tally] at m
  rw [Finset.sum_comm] at m
  simp only [Finset.sum_congr rfl inner,Finset.sum_const,Nat.nsmul_eq_mul] at m
  exact (Nat.le_of_mul_le_mul_right m hk)

theorem total_low (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V) (hc : G.Connected)
    (hdel : ∀v:V,(G.induce ({v}ᶜ : Set V)).Connected) :
    Fintype.card V*(Fintype.card V-1)+1 ≤ connected_vertex_subset_count G := by
  classical
  let n := Fintype.card V
  let Y := (Finset.Ico 1 n).biUnion (layer G)
  have pairwise : ((Finset.Ico 1 n : Finset ℕ):Set ℕ).PairwiseDisjoint (layer G) := by
    intro k hk j hj hne
    apply Finset.disjoint_left.mpr
    intro T h1 h2
    exact hne (((mem_layer _ _ _).1 h1).1.symm.trans ((mem_layer _ _ _).1 h2).1)
  have hcY : n*(n-1) ≤ Y.card := by
    rw [show Y.card=∑k∈Finset.Ico 1 n,(layer G k).card from Finset.card_biUnion pairwise]
    have h := Finset.sum_le_sum (s:=Finset.Ico 1 n) (fun k hk => layer_low G hn hc hdel k
      (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2)
    simpa [n,Nat.mul_comm] using h
  have huu : (Finset.univ : Finset V)∉Y := by
    intro h
    obtain ⟨i,hi,hT⟩ := Finset.mem_biUnion.mp h
    have hlt := (Finset.mem_Ico.mp hi).2
    have he := ((mem_layer _ _ _).1 hT).1
    rw [Finset.card_univ] at he
    exact (ne_of_lt hlt) he.symm
  let X := Finset.univ.filter (fun S : Finset V => closed G S)
  have hsub : insert (Finset.univ : Finset V) Y⊆X := by
    intro T hT
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_insert.mp hT with rfl|h
    · change (G.induce ((Finset.univ : Finset V):Set V)).Connected
      rw [Finset.coe_univ]; exact G.induceUnivIso.connected_iff.mpr hc
    · obtain ⟨i,_,hT⟩ := Finset.mem_biUnion.mp h
      exact ((mem_layer _ _ _).1 hT).2
  have hh := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem huu] at hh
  have heq : X.card=connected_vertex_subset_count G := by
    unfold connected_vertex_subset_count
    apply congrArg Finset.card
    ext S; simp [X,closed]
  rw [←heq]
  exact Nat.succ_le_succ hcY |>.trans hh

theorem single_low (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V) (hc : G.Connected)
    (hdel : ∀v:V,(G.induce ({v}ᶜ : Set V)).Connected) (v : V) :
    1+(Fintype.card V).choose 2 ≤ connected_vertex_subset_count_through G v := by
  classical
  have h := multiroot_bound G hn hc hdel {v} (Finset.singleton_nonempty v)
  have he : Fintype.card V-1+1=Fintype.card V := by omega
  simp only [Finset.card_singleton,Nat.div_one,Nat.mod_one,Nat.sub_zero,he,one_mul,zero_mul,add_zero] at h
  have eq : connected_vertex_subset_count_through_set G {v}=connected_vertex_subset_count_through G v := by
    unfold connected_vertex_subset_count_through_set connected_vertex_subset_count_through
    apply congrArg Finset.card
    ext; simp
  rwa [eq] at h

theorem pair_low (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V) (hc : G.Connected)
    (hdel : ∀v:V,(G.induce ({v}ᶜ : Set V)).Connected) (u v : V) (huv : u≠v) :
    Fintype.card V-1 ≤ connected_vertex_subset_count_through_two G u v := by
  classical
  let Y := Finset.univ.filter (fun T : Finset V => u∈T ∧ v∈T ∧ closed G T)
  let f := fun z : V => ({z}ᶜ : Finset V)
  let A := Finset.univ.erase u |>.erase v
  have hi : Function.Injective f := by intro a b h; have he := compl_injective h; simpa [f] using he
  have hcard : (A.image f).card=Fintype.card V-2 := by
    rw [Finset.card_image_of_injective _ hi,Finset.card_erase_of_mem (by simp [Ne.symm huv]),Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]; omega
  have hne : (Finset.univ:Finset V) ∉ A.image f := by
    intro h; obtain ⟨z,_,he⟩ := Finset.mem_image.mp h
    have hz : z∈f z := he ▸ Finset.mem_univ _
    simp [f] at hz
  have hs : insert (Finset.univ:Finset V) (A.image f)⊆Y := by
    intro T hT
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_insert.mp hT with rfl|h
    · simp only [Finset.mem_univ,true_and,closed,Finset.coe_univ]
      change (G.induce ((Finset.univ : Finset V):Set V)).Connected
      rw [Finset.coe_univ]
      exact G.induceUnivIso.connected_iff.mpr hc
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      have h1 := (Finset.mem_erase.mp hz).1
      have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
      have eq : ((f z):Set V)=({z}ᶜ : Set V) := by ext; simp [f]
      exact ⟨by simp [f,Ne.symm h2],by simp [f,Ne.symm h1],by change (G.induce _).Connected; rw [eq]; exact hdel z⟩
  have h := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem hne,hcard] at h
  have eq : Y.card=connected_vertex_subset_count_through_two G u v := by
    unfold connected_vertex_subset_count_through_two
    apply congrArg Finset.card
    ext; simp [Y,closed]
  omega
end CompressionStar1491
end

section
namespace CompressionStar1491
def tri (a : ℚ) := a*(a-1)/2
def rest (a l e : ℚ) := a-e+l*(1+a)+tri l
def signatureLower (k A B C l m n e f g : ℚ) :=
  rest A l e+rest B m f+rest C n g+k*(k-1)+1+
  (1+tri k)*((A+l)+(B+m)+(C+n))+
  (k-1)*((A+l)*(B+m)+(B+m)*(C+n)+(C+n)*(A+l))+(A+l)*(B+m)*(C+n)
def comparison (A b l da db : ℚ) :=
  rest A l da+4*tri b+6-db+(A+l)*(tri b+3)

theorem concentrate (k A B C l m n e f g : ℚ) (hk : 3 ≤ k)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hab : B ≤ A) (hac : C ≤ A) (hl : 0 ≤ l) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    signatureLower k A B C (l+m+n) 0 0 e f g ≤ signatureLower k A B C l m n e f g := by
  have hA : 0 ≤ A := hB.trans hab
  have hp : 0 ≤ k-2 := by linarith
  have p1 : 0 ≤ A-B := sub_nonneg.mpr hab
  have p2 : 0 ≤ A-C := sub_nonneg.mpr hac
  have positive :
    0 ≤ m*(A-B)*(k-2+C)+n*(A-C)*(k-2+B)+l*m*(k-2+C)+l*n*(k-2+B)+m*n*(k-2+A)+l*m*n := by positivity
  have eq : signatureLower k A B C l m n e f g-signatureLower k A B C (l+m+n) 0 0 e f g =
    m*(A-B)*(k-2+C)+n*(A-C)*(k-2+B)+l*m*(k-2+C)+l*n*(k-2+B)+m*n*(k-2+A)+l*m*n := by
    unfold signatureLower rest tri; ring
  linarith only [eq,positive]

theorem compress (k p q A l e f g db : ℚ) (hk : 3 ≤ k) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hA : 1 ≤ A) (hl : 0 ≤ l) (hf : f ≤ 1) (hg : g ≤ 1) (hdb : 0 ≤ db) :
    comparison A (k+p+q-4) l e db < signatureLower k A (tri p) (tri q) l 0 0 e f g := by
  let b := k+p+q-4
  let H := (1+tri k)+(k-1)*(tri p+tri q)+tri p*tri q-(3+tri b)
  let D := tri p+tri q+k*(k-1)+1+(1+tri k)*(tri p+tri q)+(k-1)*tri p*tri q-(4*tri b+6)
  have hH : 3 ≤ H := by
    obtain ⟨a,ha,rfl⟩ := exists_nonneg_add_of_le hk
    obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hp
    obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le hq
    apply sub_nonneg.mp
    dsimp [H,b,tri]
    ring_nf
    positivity
  have hD : 1 ≤ D := by
    obtain ⟨a,ha,rfl⟩ := exists_nonneg_add_of_le hk
    obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hp
    obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le hq
    apply sub_nonneg.mp
    dsimp [D,b,tri]
    ring_nf
    positivity
  have hprod : 1*3 ≤ (A+l)*H := mul_le_mul (by linarith) hH (by norm_num) (by linarith)
  have eq : signatureLower k A (tri p) (tri q) l 0 0 e f g-comparison A b l e db =
    D-f-g+db+(A+l)*H := by dsimp [signatureLower,comparison,D,H,rest,tri]; ring
  change comparison A b l e db < _
  linarith only [eq,hD,hprod,hf,hg,hdb]

theorem strict_lower (k a p q l m n e f g db : ℚ)
    (hk : 3 ≤ k) (ha : 2 ≤ a) (hp : 2 ≤ p) (hq : 2 ≤ q) (hpa : p ≤ a) (hqa : q ≤ a)
    (hl : 0 ≤ l) (hm : 0 ≤ m) (hn : 0 ≤ n) (hf : f ≤ 1) (hg : g ≤ 1) (hdb : 0 ≤ db) :
    comparison (tri a) (k+p+q-4) (l+m+n) e db < 
      signatureLower k (tri a) (tri p) (tri q) l m n e f g := by
  have mono (x y : ℚ) (hx : 2 ≤ x) (hxy : x ≤ y) : tri x ≤ tri y := by
    unfold tri
    have h := mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ y+x-1 by linarith)
    nlinarith only [h]
  have at_least (x:ℚ) (hx : 2 ≤ x) : 1 ≤ tri x := by
    have h := mono 2 x (by norm_num) hx
    norm_num [tri] at h ⊢
    linarith
  apply lt_of_lt_of_le (compress k p q (tri a) (l+m+n) e f g db hk hp hq (at_least a ha) (by positivity) hf hg hdb)
  exact concentrate _ _ _ _ _ _ _ _ _ _ hk (by linarith [at_least p hp]) (by linarith [at_least q hq])
    (mono p a hp hpa) (mono q a hq hqa) hl hm hn
end CompressionStar1491
end

section
namespace CompressionStar1491
open CycleCut1491.Word
open CompressionGlue1491.Project
noncomputable abbrev arm (a : ℕ) (ha : 2 ≤ a) (len : ℕ) : RootedGraph :=
  (List.replicate len bridge).foldl extend (first a ha)
noncomputable abbrev assembled {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v w : V) (A B C : RootedGraph) :=
  graph_glue_at_root (graph_glue_at_root (graph_glue_at_root G A.graph u A.root)
    B.graph (Sum.inl v) B.root) C.graph (Sum.inl (Sum.inl w)) C.root
noncomputable abbrev N {V : Type*} [Fintype V] (G : SimpleGraph V) : ℚ := connected_vertex_subset_count G
noncomputable abbrev H {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℚ := connected_vertex_subset_count_through G v
noncomputable abbrev P {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) : ℚ := connected_vertex_subset_count_through_two G u v
noncomputable abbrev M {V : Type*} [Fintype V] (G : SimpleGraph V) (u v w : V) : ℚ :=
  (fam G (fun S => (u∈S ∧ v∈S) ∧ w∈S)).card
noncomputable abbrev E (A : RootedGraph) : ℚ := H A.graph A.root-1
noncomputable abbrev R (A : RootedGraph) : ℚ := N A.graph-H A.graph A.root

theorem glue_N {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) :
    N (graph_glue_at_root G K x r)=N G+N K-1+(H G x-1)*(H K r-1) := by
  have h := congrArg (fun z:ℤ => (z:ℚ)) (graph_glue_connected_induced_count G K x r)
  simpa only [N,H,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_one,Int.cast_natCast] using h

theorem glue_H {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (K : SimpleGraph W) (x y : V) (r : W) :
    H (graph_glue_at_root G K x r) (Sum.inl y)=H G y+P G y x*(H K r-1) := by
  have h := congrArg (fun z:ℤ => (z:ℚ)) (graph_glue_rooted_count G K x y r)
  simpa only [H,P,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_one,Int.cast_natCast] using h

theorem glue_P {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (K : SimpleGraph W) (x y z : V) (r : W) :
    P (graph_glue_at_root G K x r) (Sum.inl y) (Sum.inl z)=P G y z+M G y z x*(H K r-1) := by
  classical
  let pred := fun S : Finset V => y∈S ∧ z∈S
  have h := weighted_fam G K x r pred (fun L h => ⟨y,h.1⟩)
  have h1 : (fam (graph_glue_at_root G K x r) (fun S => pred (glue_left_finset r S))).card =
      connected_vertex_subset_count_through_two (graph_glue_at_root G K x r) (Sum.inl y) (Sum.inl z) := by
    unfold connected_vertex_subset_count_through_two
    apply congrArg Finset.card
    ext S
    simp [fam,pred,and_assoc]
  have h2 : (fam G pred).card = connected_vertex_subset_count_through_two G y z := by
    unfold connected_vertex_subset_count_through_two
    apply congrArg Finset.card
    ext S; simp [fam,pred,and_assoc]
  rw [h1,h2] at h
  dsimp only [P,M,H,pred] at *
  exact_mod_cast h

theorem total_factors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v w : V) (A B C : RootedGraph) :
    N (assembled G u v w A B C) = R A+R B+R C+N G+
      H G u*E A+H G v*E B+H G w*E C+
      P G v u*E A*E B+P G w v*E B*E C+P G w u*E C*E A+
      M G w v u*E A*E B*E C := by
  dsimp only [assembled]
  simp only [glue_N,glue_H,glue_P]
  dsimp only [R,E]
  ring

theorem x_tri (a : ℕ) (ha : 1 ≤ a) : ((x a : ℤ) : ℚ)=tri a := by
  have hh := Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self a)
  have he : ((a*(a-1)/2 : ℕ) : ℚ)*2=(a:ℚ)*(a-1) := by
    have hz : ((a-1 : ℕ) : ℚ)=(a:ℚ)-1 := by rw [Nat.cast_sub ha]; norm_num
    rw [←hz]
    exact_mod_cast hh
  change (((a*(a-1)/2:ℕ):ℤ):ℚ)=tri a
  rw [Int.cast_natCast]
  unfold tri
  linarith only [he]

theorem choose_tri (a : ℕ) (ha : 1 ≤ a) : ((a.choose 2:ℕ):ℚ)=tri a := by
  rw [Nat.choose_two_right]
  have h := x_tri a ha
  change (((a*(a-1)/2:ℕ):ℤ):ℚ)=tri a at h
  rwa [Int.cast_natCast] at h

theorem int_tri (l : ℕ) : (((l:ℤ)*(l-1)/2 : ℤ):ℚ)=tri l := by
  have hh := Int.ediv_mul_cancel (even_iff_two_dvd.mp (Int.even_mul_pred_self (l:ℤ)))
  have ht : (((l:ℤ)*(l-1)/2 : ℤ):ℚ)*2=(l:ℚ)*(l-1) := by exact_mod_cast hh
  unfold tri; linarith

theorem arm_factors (a l : ℕ) (ha : 2 ≤ a) :
    E (arm a ha l)=tri a+l ∧ R (arm a ha l)=rest (tri a) l (delta a) := by
  have hh := fold_sig (first a ha) (List.replicate l bridge)
  rw [first_sig,bridges] at hh
  have h1 := congrArg Prod.fst hh
  have h2 := congrArg Prod.snd hh
  change (connected_vertex_subset_count (arm a ha l).graph : ℤ) =
    2*x a+1-delta a+(l:ℤ)*(x a+2)+(l:ℤ)*(l-1)/2 at h1
  change (connected_vertex_subset_count_through (arm a ha l).graph (arm a ha l).root : ℤ)-1=x a+l at h2
  have hN := congrArg (fun z:ℤ => (z:ℚ)) h1
  have hH := congrArg (fun z:ℤ => (z:ℚ)) h2
  push_cast at hN hH
  rw [x_tri a (by omega),int_tri] at hN
  rw [x_tri a (by omega)] at hH
  constructor
  · exact hH
  · dsimp only [R,N,H,rest]
    linarith only [hN,hH]

theorem pure_value (a b m n : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hn : a+b+(m+3)=n+2) :
    N (cut_chain_graph n (m+3) a b)=comparison (tri a) b m (delta a) (delta b) := by
  have hh := pure_indexed a b (m+2) n ha hb (by omega) (by omega)
  rw [obj,bridges] at hh
  change (connected_vertex_subset_count (cut_chain_graph n (m+3) a b):ℤ)=
    (2*x a+1-delta a+((m+2:ℕ):ℤ)*(x a+2)+((m+2:ℕ):ℤ)*(((m+2:ℕ):ℤ)-1)/2)+
      (2*x b+1-delta b)-1+(x a+((m+2:ℕ):ℤ))*x b at hh
  have h := congrArg (fun z:ℤ => (z:ℚ)) hh
  simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_one,Int.cast_ofNat_Int,Int.cast_natCast,
    int_tri,x_tri a (by omega),x_tri b (by omega)] at h
  dsimp only [N]
  rw [h]
  dsimp [comparison,rest,tri]
  push_cast
  ring
end CompressionStar1491
end

section
namespace CompressionStar1491
open CycleCut1491.Word
open CompressionGlue1491.Project

theorem triple_pos {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected) (u v w : V) :
    1 ≤ M G u v w := by
  classical
  have h : 0 < (fam G (fun S => (u∈S ∧ v∈S) ∧ w∈S)).card := by
    apply Finset.card_pos.mpr
    refine ⟨Finset.univ,(mem_fam _ _ _).2 ⟨by simp,?_⟩⟩
    rw [Finset.coe_univ]; exact G.induceUnivIso.connected_iff.mpr hG
  dsimp only [M]
  exact_mod_cast (show 1 ≤ _ from h)

end CompressionStar1491
end

section
namespace CompressionStar1491
open CycleCut1491 CycleCut1491.Word CompressionGlue1491
theorem arm_shape (a len : ℕ) (ha : 2 ≤ a) : valid (arm a ha len) ∧ away (arm a ha len)=len ∧
    Fintype.card (arm a ha len).V=a+len := by
  have h := folds_valid (first a ha) (start_valid a ha).1 (List.replicate len bridge)
  rw [(start_valid a ha).2,List.length_replicate,zero_add] at h
  have hh := fold_size (first a ha) (List.replicate len bridge)
  change Fintype.card (arm a ha len).V=Fintype.card (Fin a)+_+_ at hh
  rw [Fintype.card_fin,List.length_replicate,mass_bridges,add_zero] at hh
  exact ⟨h.1,h.2,hh⟩

end CompressionStar1491
end

section
namespace CompressionStar1491
open CycleCut1491 CycleCut1491.Word
noncomputable abbrev prolong (A : RootedGraph) (t : ℕ) := (List.replicate t bridge).foldl extend A
theorem prolong_factors (A : RootedGraph) (t : ℕ) :
    E (prolong A t)=E A+t ∧ R (prolong A t)=rest (E A) t (E A-R A) := by
  have h := fold_sig A (List.replicate t bridge)
  rw [bridges] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change (connected_vertex_subset_count (prolong A t).graph : ℤ) =
    (connected_vertex_subset_count A.graph:ℤ)+(t:ℤ)*(((connected_vertex_subset_count_through A.graph A.root:ℤ)-1)+2)+(t:ℤ)*(t-1)/2 at h1
  change (connected_vertex_subset_count_through (prolong A t).graph (prolong A t).root : ℤ)-1=
    (connected_vertex_subset_count_through A.graph A.root : ℤ)-1+t at h2
  have hN := congrArg (fun z:ℤ => (z:ℚ)) h1
  have hH := congrArg (fun z:ℤ => (z:ℚ)) h2
  push_cast at hN hH
  rw [int_tri] at hN
  constructor
  · exact hH
  · dsimp only [R,E,N,H,rest]
    linarith only [hN,hH]

theorem prolong_shape (A : RootedGraph) (hA : valid A) (t : ℕ) :
    valid (prolong A t) ∧ away (prolong A t)=away A+t ∧ Fintype.card (prolong A t).V=Fintype.card A.V+t := by
  obtain ⟨hh,ha⟩ := folds_valid A hA (List.replicate t bridge)
  have hc := fold_size A (List.replicate t bridge)
  simp only [List.length_replicate,mass_bridges,add_zero] at ha hc
  exact ⟨hh,ha,hc⟩

theorem closing_shape (A : RootedGraph) (hA : valid A) (t b : ℕ) (hb : 2 ≤ b) :
    let H := close (prolong A t) b hb
    H.graph.Connected ∧ Fintype.card H.V+1=Fintype.card A.V+t+b ∧ cut_vertex_count H.graph=away A+t+1 := by
  let X := prolong A t
  obtain ⟨hX,hh,hsize⟩ := prolong_shape A hA t
  let z : Fin b := ⟨0,by omega⟩
  have he := end_good b hb
  have hn : ∃v:Fin b,v≠z := ⟨⟨1,by omega⟩,by intro h; have := congrArg Fin.val h; change 1=0 at this; omega⟩
  have cut := glued_cuts X.graph (cut_end_gadget b hb) X.root z hX.1 he.1 hX.2 hn he.2
  have card := glue_vertex_card_add_one (V:=X.V) z
  rw [Fintype.card_fin] at card
  change Fintype.card (close X b hb).V+1=Fintype.card X.V+b at card
  change Fintype.card X.V=_ at hsize
  rw [hsize] at card
  refine ⟨join_conn _ _ _ _ hX.1 he.1,card,?_⟩
  change (cuts (graph_glue_at_root X.graph (cut_end_gadget b hb) X.root z)).card=_
  rw [cut,Finset.card_map,Finset.card_insert_of_notMem (Finset.notMem_erase _ _)]
  exact congrArg (·+1) hh

end CompressionStar1491
end

section
namespace CompressionNumbers1491
open CompressionStar1491
structure Stats where
  one : ℚ
  two : ℚ
  three : ℚ
  outside : ℚ
deriving DecidableEq
def empty : Stats := ⟨0,0,0,0⟩
def plus (a b : Stats) : Stats :=
  ⟨a.one+b.one,a.two+b.two+a.one*b.one,a.three+b.three+a.two*b.one+a.one*b.two,a.outside+b.outside⟩
def atom (x s : ℚ) : Stats := ⟨x,0,0,s⟩
def value (k : ℚ) (z : Stats) : ℚ := z.outside+2*tri k+1+(1+tri k)*z.one+(k-1)*z.two+z.three
theorem assoc (a b c : Stats) : plus (plus a b) c=plus a (plus b c) := by
  cases a; cases b; cases c; unfold plus; congr 1 <;> ring
theorem comm (a b : Stats) : plus a b=plus b a := by
  cases a; cases b; unfold plus; congr 1 <;> ring
@[simp] theorem empty_left (a : Stats) : plus empty a=a := by cases a; simp [plus,empty]
@[simp] theorem empty_right (a : Stats) : plus a empty=a := (comm a _).trans (empty_left a)

structure Port where
  size : ℕ
  len : ℕ
  valid : 2 ≤ size
def extra (p : Port) : ℚ := (p.size-2 : ℕ)
def delta (p : Port) : ℚ := if p.size=3 then 1 else 0
def base (p : Port) : ℚ := tri p.size
def weight (p : Port) : ℚ := base p+p.len
def single (p : Port) : Stats := atom (weight p) (rest (base p) p.len (delta p))
def strip (p : Port) : Port := {p with len:=0}
def stats : List Port → Stats
  | [] => empty
  | p::ps => plus (single p) (stats ps)
def lengths (ps : List Port) : ℕ := (ps.map Port.len).sum
def mass (ps : List Port) : ℕ := (ps.map (fun p => p.size-2)).sum
def unmarked (ps : List Port) := ps.map strip

theorem extra_size (p : Port) : (p.size:ℚ)=2+extra p := by
  have h := p.valid
  unfold extra
  rw [Nat.cast_sub h]
  norm_num
theorem base_formula (p : Port) : base p=1+2*extra p+tri (extra p) := by
  unfold base
  rw [extra_size]
  unfold tri; ring
theorem tri_extra (p : Port) : 0 ≤ tri (extra p) := by
  unfold extra
  cases h : p.size-2 with
  | zero => norm_num [tri]
  | succ n => unfold tri; push_cast; ring_nf; positivity
theorem extra_nonneg (p : Port) : 0 ≤ extra p := by unfold extra; positivity
theorem base_ge (p : Port) : 1 ≤ base p := by rw [base_formula]; linarith [extra_nonneg p,tri_extra p]
theorem sum_nonneg (ps : List Port) : 0 ≤ (stats ps).one := by
  induction ps with
  | nil => rfl
  | cons p ps ih => change 0 ≤ base p+p.len+(stats ps).one; linarith [base_ge p]

def ext (x z l : ℚ) := atom (x+l) (rest x l (x-z))

theorem transfer (k x z l : ℚ) (p : Port) (restS : Stats) (hk : 2 ≤ k) (hL : 0 ≤ l)
    (hx : base p ≤ x) (hrest : 0 ≤ restS.one) :
    value k (plus (ext x z (l+p.len)) (plus (single (strip p)) restS)) ≤ 
    value k (plus (ext x z l) (plus (single p) restS)) := by
  have eq : value k (plus (ext x z l) (plus (single p) restS))-
      value k (plus (ext x z (l+p.len)) (plus (single (strip p)) restS)) =
      (p.len:ℚ)*(x+l-base p)*(k-2+restS.one) := by
    dsimp [value,plus,ext,single,strip,weight,base,delta,atom,rest,tri]; ring
  have h1 : 0 ≤ x+l-base p := by linarith
  have h2 : 0 ≤ k-2+restS.one := by linarith
  have h := mul_nonneg (mul_nonneg (show 0 ≤ (p.len:ℚ) by positivity) h1) h2
  linarith only [eq,h]

theorem concentrate (k x z l : ℚ) (doneS : Stats) (ps : List Port) (hk : 2 ≤ k)
    (hL : 0 ≤ l) (hd : 0 ≤ doneS.one) (hx : ∀p∈ps,base p ≤ x) :
    value k (plus (ext x z (l+lengths ps)) (plus doneS (stats (unmarked ps)))) ≤ 
      value k (plus (ext x z l) (plus doneS (stats ps))) := by
  induction ps generalizing doneS l with
  | nil => simp [lengths,unmarked,stats]
  | cons p ps ih =>
    let t := (p.len:ℚ)
    let D := plus (single (strip p)) doneS
    have hD : 0 ≤ D.one := by change 0 ≤ base p+(0:ℕ)+(doneS.one); linarith [base_ge p]
    have h1 := ih (l+t) D (by dsimp [t]; positivity) hD (fun v hv => hx v (List.mem_cons_of_mem _ hv))
    have h2 := transfer k x z l p (plus doneS (stats ps)) hk hL (hx p (List.mem_cons_self ..))
      (add_nonneg hd (sum_nonneg ps))
    have rearrange (a b c:Stats) : plus a (plus b c)=plus b (plus a c) := by
      rw [←assoc,comm a b,assoc]
    simp only [lengths,List.map_cons,List.sum_cons,Nat.cast_add] at h1 ⊢
    change _ ≤ value k (plus (ext x z l) (plus doneS (plus (single p) (stats ps))))
    rw [rearrange doneS (single p)]
    apply le_trans _ h2
    dsimp only [D,t] at h1
    simp only [assoc] at h1
    simpa only [unmarked,List.map_cons,stats,rearrange doneS (single (strip p)),add_assoc] using h1

/-- U is the total number of extra end vertices, T is the sum of their triangle numbers, and B the sum of their pair products. -/
def tsum (ps : List Port) : ℚ := (ps.map (fun p => tri (extra p))).sum
def pairs : List Port → ℚ
  | [] => 0
  | p::ps => extra p*(mass ps:ℚ)+pairs ps

theorem stripped (ps : List Port) :
    let S := stats (unmarked ps)
    let m := (ps.length:ℚ)
    let U := (mass ps:ℚ)
    let T := tsum ps
    let B := pairs ps
    S.one=m+T+2*U ∧ tri U=T+B ∧ 0 ≤ T ∧ 0 ≤ B ∧
    tri m+(m-1)*(T+2*U)+4*B ≤ S.two ∧ 0 ≤ S.three ∧ S.one-m ≤ S.outside := by
  dsimp only
  induction ps with
  | nil => norm_num [unmarked,stats,empty,mass,tsum,pairs,tri]
  | cons p ps ih =>
    obtain ⟨h1,htri,hT,hB,h2,h3,h4⟩ := ih
    let S := stats (unmarked ps)
    let m := (ps.length:ℚ)
    let U := (mass ps:ℚ)
    let T := tsum ps
    let B := pairs ps
    let u := extra p
    let t := tri u
    have hu : 0 ≤ u := extra_nonneg p
    have ht : 0 ≤ t := tri_extra p
    have hm : 0 ≤ m := by dsimp [m]; positivity
    have hU : 0 ≤ U := by dsimp [U]; positivity
    have hdelta : delta p ≤ 1 := by unfold delta; split <;> norm_num
    have htwo : 0 ≤ S.two := by
      cases hh : ps.length with
      | zero =>
        have he : ps=[] := List.length_eq_zero_iff.mp hh
        simp [S,he,unmarked,stats,empty]
      | succ j =>
        have hmn : 1 ≤ m := by dsimp [m]; rw [hh]; push_cast; linarith
        have hmtri : 0 ≤ tri m := by unfold tri; positivity
        change _ ≤ S.two at h2
        have hmul := mul_nonneg (sub_nonneg.mpr hmn) (show 0 ≤ T+2*U by linarith)
        linarith
    have mulT : 0 ≤ (2*u+t)*(T+2*U)-4*u*U := by
      have eq : (2*u+t)*(T+2*U)-4*u*U=2*u*T+t*(T+2*U) := by ring
      rw [eq]; positivity
    change S.one=m+T+2*U at h1
    change tri U=T+B at htri
    change tri m+(m-1)*(T+2*U)+4*B ≤ S.two at h2
    change 0 ≤ S.three at h3
    change S.one-m ≤ S.outside at h4
    change 0 ≤ T at hT
    change 0 ≤ B at hB
    have hnext : stats (unmarked (p::ps))=plus (atom (base p) (base p-delta p)) S := by
      change plus (single (strip p)) S = plus (atom (base p) (base p-delta p)) S
      congr 1
      unfold single strip weight base delta rest tri atom
      dsimp only
      congr 1 <;> push_cast <;> ring
    have hmass : ((mass (p::ps)):ℚ)=u+U := by simp [mass,u,extra,U]
    have ht' : tsum (p::ps)=t+T := rfl
    have hb' : pairs (p::ps)=u*U+B := rfl
    rw [hnext,hmass,ht',hb']
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,plus,atom]
    have hbase : base p=1+2*u+t := base_formula p
    rw [hbase,h1]
    refine ⟨by ring,?_,by linarith,by positivity,?_,?_,?_⟩
    · dsimp [t,tri] at htri ⊢; linarith only [htri,show (u+U)*(u+U-1)/2=u*(u-1)/2+U*(U-1)/2+u*U by ring]
    · dsimp only [tri] at h2 ⊢
      nlinarith only [h2,mulT]
    · have hp := mul_nonneg (show 0 ≤ 1+2*u+t by linarith) htwo
      linarith
    · linarith
end CompressionNumbers1491
end

section
namespace CompressionNumbers1491
open CompressionStar1491
def target (x z t m b db : ℚ) := rest x (t+m) (x-z)+(2*tri b+1-db)+(x+t+m)*(1+tri b)
def oldN (k : ℚ) (S : Stats) := S.outside+2*tri k+1+(1+tri k)*S.one+(k-1)*S.two+S.three
def oldH (k : ℚ) (S : Stats) := 1+tri k+(k-1)*S.one+S.two

theorem coefficients (k m U T B : ℚ) (hm : 2 ≤ m) (hk : m+1 ≤ k)
    (hU : 0 ≤ U) (hT : 0 ≤ T) (hB : 0 ≤ B) :
    let s := m+T+2*U
    let p := tri m+(m-1)*(T+2*U)+4*B
    let x := tri k+k*U+T+B
    3 ≤ 1+tri k+(k-1)*s+p-(1+x+m) ∧
      -1 ≤ s-m+2*tri k+1+(1+tri k)*s+(k-1)*p-
        (2*x+1+m*(x+2)+tri m) := by
  obtain ⟨a,ha,rfl⟩ := exists_nonneg_add_of_le hm
  obtain ⟨b,hb,rfl⟩ := exists_nonneg_add_of_le hk
  constructor <;> apply sub_nonneg.mp <;> dsimp [tri] <;> ring_nf <;> positivity

theorem aggregate (k : ℚ) (ps : List Port) (hm : 2 ≤ (ps.length:ℚ)) (hk : (ps.length:ℚ)+1 ≤ k) :
    let S := stats (unmarked ps)
    let m := (ps.length:ℚ)
    let b := k+(mass ps:ℚ)
    3 ≤ oldH k S-(1+tri b+m) ∧ -1 ≤ oldN k S-(2*tri b+1+m*(tri b+2)+tri m) := by
  dsimp only
  let S := stats (unmarked ps)
  let m := (ps.length:ℚ)
  let U := (mass ps:ℚ)
  let T := tsum ps
  let B := pairs ps
  obtain ⟨h1,hx,hT,hB,h2,h3,h4⟩ := stripped ps
  change S.one=m+T+2*U at h1
  change tri U=T+B at hx
  change tri m+(m-1)*(T+2*U)+4*B ≤ S.two at h2
  change 0 ≤ S.three at h3
  change S.one-m ≤ S.outside at h4
  have htri : tri (k+U)=tri k+k*U+T+B := by rw [add_assoc (tri k+k*U) T B,←hx]; unfold tri; ring
  have ar := coefficients k m U T B hm hk (by dsimp [U]; positivity) hT hB
  dsimp only at ar
  have grow := mul_le_mul_of_nonneg_left h2 (show 0 ≤ k-1 by dsimp [m] at *; linarith)
  change 3 ≤ oldH k S-(1+tri (k+U)+m) ∧ -1 ≤ oldN k S-(2*tri (k+U)+1+m*(tri (k+U)+2)+tri m)
  rw [htri]
  unfold oldH oldN
  rw [h1] at h4 ⊢
  constructor <;> linarith only [ar.1,ar.2,h2,h3,h4,grow]

theorem strict_compression (k x z l db : ℚ) (ps : List Port) (hm : 2 ≤ (ps.length:ℚ))
    (hk : (ps.length:ℚ)+1 ≤ k) (hL : 0 ≤ l) (hX : 1 ≤ x) (hdb : 0 ≤ db)
    (hx : ∀p∈ps,base p ≤ x) :
    target x z (l+lengths ps) ps.length (k+mass ps) db < 
      value k (plus (ext x z l) (stats ps)) := by
  let t := l+(lengths ps:ℚ)
  let m := (ps.length:ℚ)
  let b := k+(mass ps:ℚ)
  let S := stats (unmarked ps)
  have h := concentrate k x z l empty ps (by linarith) hL (by norm_num [empty]) hx
  simp only [empty_left] at h
  have co := aggregate k ps hm hk
  change 3 ≤ oldH k S-(1+tri b+m) ∧ -1 ≤ oldN k S-(2*tri b+1+m*(tri b+2)+tri m) at co
  have ht : 1 ≤ x+t := by dsimp [t]; linarith [show 0 ≤ (lengths ps:ℚ) by positivity]
  have mul := mul_le_mul (a:=1) (c:=3) ht co.1 (by norm_num) (by linarith)
  have diff : value k (plus (ext x z t) S)-target x z t m b db=
    (oldN k S-(2*tri b+1+m*(tri b+2)+tri m))+db+(x+t)*(oldH k S-(1+tri b+m)) := by
    unfold value plus ext atom target rest tri oldN oldH
    dsimp only
    unfold tri
    ring
  apply lt_of_lt_of_le _ h
  change target x z t m b db < value k (plus (ext x z t) S)
  linarith only [diff,co.2,mul,hdb]
end CompressionNumbers1491
end

section
namespace CompressionFiber1491
open TerminalCore1491
open CycleCut1491.Word CompressionStar1491 CompressionNumbers1491

def port {k : ℕ} (p : Branch k) : Port := ⟨p.size,p.len,p.hsize⟩
def data {k : ℕ} (ps : List (Branch k)) := ps.map port

def Bounds {k : ℕ} (D : State k) (ps : List (Branch k)) : Prop :=
  let S := stats (data ps)
  D.rooted.graph.Connected ∧
  oldN k S ≤ N D.rooted.graph ∧
  (∀ v : Fin k, v ∉ ps.map Branch.site → oldH k S ≤ H D.rooted.graph (D.embed v)) ∧
  (∀ v w : Fin k, v ≠ w → v ∉ ps.map Branch.site → w ∉ ps.map Branch.site →
      (k:ℚ)-1+S.one ≤ P D.rooted.graph (D.embed v) (D.embed w))

theorem base_bounds {k : ℕ} (G : SimpleGraph (Fin k)) (u : Fin k) (hk : 3 ≤ k)
    (hc : G.Connected) (hdel : ∀ v : Fin k, (G.induce ({v}ᶜ : Set (Fin k))).Connected) :
    Bounds (start G u) [] := by
  have hk' : 3 ≤ Fintype.card (Fin k) := by simpa using hk
  have hs : ((k-1 : ℕ):ℚ)=(k:ℚ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
  have hN := total_low G hk' hc hdel
  rw [Fintype.card_fin] at hN
  have hN' : ((k*(k-1)+1 : ℕ):ℚ) ≤ N G := by exact_mod_cast hN
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,hs] at hN'
  refine ⟨hc,?_,?_,?_⟩
  · change oldN k empty ≤ N G
    dsimp [oldN,empty,tri]; linarith only [hN']
  · intro v _
    have h := single_low G hk' hc hdel v
    rw [Fintype.card_fin] at h
    have h' : 1+((k.choose 2:ℕ):ℚ) ≤ H G v := by exact_mod_cast h
    rw [choose_tri k (by omega)] at h'
    change oldH k empty ≤ H G v
    simpa [oldH,empty] using h'
  · intro v w hvw _ _
    have h := pair_low G hk' hc hdel v w hvw
    rw [Fintype.card_fin] at h
    change (k:ℚ)-1+0 ≤ P G v w
    rw [add_zero,←hs]
    exact_mod_cast h

theorem branch_bounds {k : ℕ} (G : SimpleGraph (Fin k)) (u : Fin k) (hk : 3 ≤ k)
    (hc : G.Connected) (hdel : ∀ v : Fin k, (G.induce ({v}ᶜ : Set (Fin k))).Connected)
    (ps : List (Branch k)) (hn : (ps.map Branch.site).Nodup) : Bounds (branches G u ps) ps := by
  induction ps with
  | nil => exact base_bounds G u hk hc hdel
  | cons p ps ih =>
    obtain ⟨hp,hn'⟩ := List.nodup_cons.mp hn
    let D := branches G u ps
    let K := arm p.size p.hsize p.len
    let S := stats (data ps)
    let w := weight (port p)
    let z := (single (port p)).outside
    have hF := arm_factors p.size p.len p.hsize
    have hE : E K=w := hF.1
    have hR : R K=z := by
      dsimp only [K,z,single,port,base,CompressionNumbers1491.delta,atom]
      simpa only [CycleCut1491.Word.delta,apply_ite (fun y:ℤ => (y:ℚ)),Int.cast_one,Int.cast_zero] using hF.2
    have hw : 0 ≤ w := by
      change 0 ≤ base (port p)+(p.len:ℚ)
      linarith [base_ge (port p)]
    have hkcon := (arm_shape p.size p.len p.hsize).1.1
    obtain ⟨hD,hN,hH,hP⟩ := ih hn'
    change D.rooted.graph.Connected at hD
    change oldN k S ≤ N D.rooted.graph at hN
    have Nplus : N (graft D p.site K).rooted.graph =
        N D.rooted.graph+z+H D.rooted.graph (D.embed p.site)*w := by
      change N (graph_glue_at_root D.rooted.graph K.graph (D.embed p.site) K.root) = _
      rw [glue_N D.rooted.graph K.graph (D.embed p.site) K.root,←hE,←hR]
      dsimp only [R,E]; ring
    have idN : oldN k (stats (data (p::ps)))=oldN k S+z+oldH k S*w := by
      change oldN k (plus (atom w z) S)=_
      dsimp [oldN,oldH,plus,atom]; ring
    have idH : oldH k (stats (data (p::ps)))=oldH k S+((k:ℚ)-1+S.one)*w := by
      change oldH k (plus (atom w z) S)=_
      dsimp [oldH,plus,atom]; ring
    refine ⟨CycleCut1491.join_conn _ _ _ _ hD hkcon,?_,?_,?_⟩
    · change oldN k (stats (data (p::ps))) ≤ N (graft D p.site K).rooted.graph
      rw [idN,Nplus]
      exact add_le_add (add_le_add_left hN z) (mul_le_mul_of_nonneg_right (hH p.site hp) hw)
    · intro v hv
      obtain ⟨hvp,hvt⟩ : v ≠ p.site ∧ v ∉ ps.map Branch.site := by simpa using hv
      change oldH k (stats (data (p::ps))) ≤ H (graph_glue_at_root D.rooted.graph K.graph (D.embed p.site) K.root) (Sum.inl (D.embed v))
      rw [idH,glue_H]
      change _ ≤ H D.rooted.graph (D.embed v)+P D.rooted.graph (D.embed v) (D.embed p.site)*E K
      rw [hE]
      exact add_le_add (hH v hvt) (mul_le_mul_of_nonneg_right (hP v p.site hvp hvt hp) hw)
    · intro v v' hvv hvm hv'm
      obtain ⟨_,hvt⟩ : v ≠ p.site ∧ v ∉ ps.map Branch.site := by simpa using hvm
      obtain ⟨_,hvt'⟩ : v' ≠ p.site ∧ v' ∉ ps.map Branch.site := by simpa using hv'm
      change (k:ℚ)-1+(w+S.one) ≤ P (graph_glue_at_root D.rooted.graph K.graph (D.embed p.site) K.root) (Sum.inl (D.embed v)) (Sum.inl (D.embed v'))
      rw [glue_P]
      change _ ≤ P D.rooted.graph (D.embed v) (D.embed v')+M D.rooted.graph (D.embed v) (D.embed v') (D.embed p.site)*E K
      rw [hE]
      have hh := hP v v' hvv hvt hvt'
      change (k:ℚ)-1+S.one ≤ P D.rooted.graph (D.embed v) (D.embed v') at hh
      have hh' := mul_le_mul_of_nonneg_right (triple_pos D.rooted.graph hD (D.embed v) (D.embed v') (D.embed p.site)) hw
      linarith only [hh,hh']

theorem full_lower {k : ℕ} (G : SimpleGraph (Fin k)) (u : Fin k) (ps : List (Branch k))
    (A : RootedGraph) (len : ℕ) (hk : 3 ≤ k) (hc : G.Connected)
    (hdel : ∀ v : Fin k, (G.induce ({v}ᶜ : Set (Fin k))).Connected)
    (hn : (ps.map Branch.site).Nodup) (hu : u ∉ ps.map Branch.site) (hx : 1 ≤ E A) :
    value k (plus (ext (E A) (R A) len) (stats (data ps))) ≤ N (original G u ps A len).graph := by
  let D := branches G u ps
  let S := stats (data ps)
  let K := prolong A len
  obtain ⟨_,hN,hH,_⟩ := branch_bounds G u hk hc hdel ps hn
  have f := prolong_factors A len
  have hE : E K=E A+len := f.1
  have hR : R K=rest (E A) len (E A-R A) := f.2
  have lhs : value k (plus (ext (E A) (R A) len) S)=
    oldN k S+rest (E A) len (E A-R A)+oldH k S*(E A+len) := by
    dsimp [value,plus,ext,atom,oldN,oldH]; ring
  have rhs : N (original G u ps A len).graph=N D.rooted.graph+R K+H D.rooted.graph (D.embed u)*E K := by
    change N (graph_glue_at_root D.rooted.graph K.graph (D.embed u) K.root)=_
    rw [glue_N D.rooted.graph K.graph (D.embed u) K.root]; dsimp only [R,E]; ring
  rw [lhs,rhs,hE,hR]
  exact add_le_add (add_le_add_left hN _) (mul_le_mul_of_nonneg_right (hH u hu) (by linarith))
end CompressionFiber1491
end

section
namespace CompressionFiber1491
open TerminalCore1491
open CycleCut1491 CycleCut1491.Word CompressionStar1491 CompressionGlue1491

theorem embeds {k : ℕ} (G : SimpleGraph (Fin k)) (u : Fin k) (ps : List (Branch k)) :
    Function.Injective (branches G u ps).embed := by
  induction ps with
  | nil => exact Function.injective_id
  | cons p ps ih =>
    intro v w he
    exact ih (Sum.inl.inj he)

theorem other_site {k : ℕ} (hk : 2 ≤ k) (v : Fin k) : ∃ w : Fin k, w ≠ v := by
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  by_cases h : a=v
  · exact ⟨b,by rw [←h]; intro he; have hh := congrArg Fin.val he; change 1=0 at hh; omega⟩
  · exact ⟨a,h⟩

theorem other_embed {k : ℕ} (G : SimpleGraph (Fin k)) (u : Fin k) (ps : List (Branch k)) (hk : 2 ≤ k) (v : Fin k) :
    ∃ y, y ≠ (branches G u ps).embed v := by
  obtain ⟨w,hw⟩ := other_site hk v
  exact ⟨(branches G u ps).embed w,fun h => hw (embeds G u ps h)⟩

theorem count_shape {k : ℕ} (G : SimpleGraph (Fin k)) (u : Fin k) (ps : List (Branch k))
    (hk : 3 ≤ k) (hc : G.Connected) (hdel : ∀ v : Fin k, (G.induce ({v}ᶜ : Set (Fin k))).Connected)
    (hn : (ps.map Branch.site).Nodup) :
    let D := branches G u ps
    D.rooted.graph.Connected ∧
    Fintype.card D.rooted.V=bigger ps+span 0 ps ∧ cut_vertex_count D.rooted.graph=span 0 ps ∧
      ∀ v : Fin k, v ∉ ps.map Branch.site → D.embed v ∉ cuts D.rooted.graph := by
  induction ps with
  | nil =>
    have he : cuts G=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv; exact ((mem_cuts G v).1 hv) (hdel v)
    refine ⟨hc,by change Fintype.card (Fin k)=k+0+0; simp,?_,?_⟩
    · change (cuts G).card=span 0 []
      simp [he,span]
    · intro v _; change v ∉ cuts G; simp [he]
  | cons p ps ih =>
    obtain ⟨hp,hn'⟩ := List.nodup_cons.mp hn
    let D := branches G u ps
    let K := arm p.size p.hsize p.len
    obtain ⟨hD,hsize,hcuts,hfree⟩ := ih hn'
    change D.rooted.graph.Connected at hD
    change Fintype.card D.rooted.V=bigger ps+span 0 ps at hsize
    change cut_vertex_count D.rooted.graph=span 0 ps at hcuts
    obtain ⟨hK,haway,hcard⟩ := arm_shape p.size p.len p.hsize
    change valid K at hK
    change away K=p.len at haway
    change Fintype.card K.V=p.size+p.len at hcard
    have cs := glue_cut_formula D.rooted.graph K.graph (D.embed p.site) K.root hD hK.1
      (other_embed G u ps (by omega) p.site) hK.2
    rw [Finset.erase_eq_of_notMem (hfree p.site hp)] at cs
    change cut_vertex_count (graft D p.site K).rooted.graph=cut_vertex_count D.rooted.graph+away K+1 at cs
    rw [hcuts,haway] at cs
    have sz := glue_vertex_card_add_one (V:=D.rooted.V) K.root
    change Fintype.card (graft D p.site K).rooted.V+1=Fintype.card D.rooted.V+Fintype.card K.V at sz
    rw [hsize,hcard] at sz
    have he : bigger (p::ps)=bigger ps+(p.size-2) := by simp [bigger]; omega
    have ht : span 0 (p::ps)=span 0 ps+p.len+1 := by simp [span]; omega
    have hv := p.hsize
    refine ⟨join_conn _ _ _ _ hD hK.1,?_,?_,?_⟩
    · change Fintype.card (graft D p.site K).rooted.V=bigger (p::ps)+span 0 (p::ps)
      rw [he,ht]; omega
    · change cut_vertex_count (graft D p.site K).rooted.graph=span 0 (p::ps)
      rwa [ht]
    · intro v h
      obtain ⟨hvp,hvt⟩ : v ≠ p.site ∧ v ∉ ps.map Branch.site := by simpa using h
      change Sum.inl (D.embed v) ∉ cuts (graph_glue_at_root D.rooted.graph K.graph (D.embed p.site) K.root)
      rw [left_cut D.rooted.graph K.graph (D.embed p.site) (D.embed v) K.root
        (fun he => hvp (embeds G u ps he)) hK.1]
      exact hfree v hvt

theorem original_shape {k : ℕ} (G : SimpleGraph (Fin k)) (u : Fin k) (ps : List (Branch k))
    (A : RootedGraph) (len : ℕ) (hk : 3 ≤ k) (hc : G.Connected)
    (hdel : ∀ v : Fin k, (G.induce ({v}ᶜ : Set (Fin k))).Connected) (hA : valid A)
    (hn : (ps.map Branch.site).Nodup) (hu : u ∉ ps.map Branch.site) :
    let T := original G u ps A len
    T.graph.Connected ∧ Fintype.card T.V+1=Fintype.card A.V+span len ps+bigger ps ∧
    cut_vertex_count T.graph=away A+span len ps+1 := by
  let D := branches G u ps
  let K := prolong A len
  obtain ⟨hD,hsize,hcuts,hfree⟩ := count_shape G u ps hk hc hdel hn
  obtain ⟨hK,haway,hcard⟩ := prolong_shape A hA len
  change D.rooted.graph.Connected at hD
  change valid K at hK
  change away K=away A+len at haway
  change Fintype.card K.V=Fintype.card A.V+len at hcard
  have cs := glue_cut_formula D.rooted.graph K.graph (D.embed u) K.root hD hK.1
      (other_embed G u ps (by omega) u) hK.2
  rw [Finset.erase_eq_of_notMem (hfree u hu)] at cs
  change cut_vertex_count (original G u ps A len).graph=cut_vertex_count D.rooted.graph+away K+1 at cs
  rw [hcuts,haway] at cs
  have sz := glue_vertex_card_add_one (V:=D.rooted.V) K.root
  change Fintype.card (original G u ps A len).V+1=Fintype.card D.rooted.V+Fintype.card K.V at sz
  rw [hsize,hcard] at sz
  have eq : span len ps=len+span 0 ps := by simp [span]; omega
  exact ⟨join_conn _ _ _ _ hD hK.1,by rw [eq]; omega,by rw [eq]; omega⟩
end CompressionFiber1491
end

section
namespace CompressionFiber1491
open TerminalCore1491
open CycleCut1491 CycleCut1491.Word CompressionStar1491 CompressionNumbers1491

theorem close_at_span (A : RootedGraph) (b t m : ℕ) (hb : 2 ≤ b) :
    N (close (prolong A (t+m)) b hb).graph=target (E A) (R A) t m b (CycleCut1491.Word.delta b) := by
  let X := prolong A (t+m)
  have g := glue_N X.graph (cut_end_gadget b hb) X.root (⟨0,by omega⟩:Fin b)
  have he := end_signature b hb
  have e1 := congrArg (fun z:ℤ => (z:ℚ)) he.1
  have e2 := congrArg (fun z:ℤ => (z:ℚ)) he.2
  change ((connected_vertex_subset_count (cut_end_gadget b hb):ℤ):ℚ) = ((2*x b+1-CycleCut1491.Word.delta b:ℤ):ℚ) at e1
  change ((connected_vertex_subset_count_through (cut_end_gadget b hb) ⟨0,by omega⟩:ℤ):ℚ) = ((x b+1:ℤ):ℚ) at e2
  simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_one,Int.cast_ofNat_Int,Int.cast_natCast,x_tri b (by omega)] at e1 e2
  change N (cut_end_gadget b hb)=_ at e1
  change H (cut_end_gadget b hb) ⟨0,by omega⟩=_ at e2
  rw [e1,e2] at g
  have hf := prolong_factors A (t+m)
  change E X=E A+((t+m:ℕ):ℚ) ∧ R X=rest (E A) ((t+m:ℕ):ℚ) (E A-R A) at hf
  have hx : H X.graph X.root=E X+1 := by dsimp only [E]; ring
  have hN : N X.graph=R X+H X.graph X.root := by dsimp only [R]; ring
  change N (graph_glue_at_root X.graph (cut_end_gadget b hb) X.root ⟨0,by omega⟩)=_
  rw [g,hN,hx,hf.1,hf.2]
  dsimp only [target,rest,tri]
  push_cast; ring

theorem compare_any {k : ℕ} (G : SimpleGraph (Fin k)) (u : Fin k) (ps : List (Branch k))
    (A : RootedGraph) (len : ℕ) (hc : G.Connected) (hdel : ∀ v : Fin k, (G.induce ({v}ᶜ : Set (Fin k))).Connected)
    (hm : 2 ≤ ps.length) (hk : ps.length+1 ≤ k)
    (hn : (ps.map Branch.site).Nodup) (hu : u ∉ ps.map Branch.site)
    (hdom : ∀ p ∈ ps, p.size.choose 2 + 1 ≤ connected_vertex_subset_count_through A.graph A.root)
    (hb : 2 ≤ bigger ps) :
    connected_vertex_subset_count (close (along A (span len ps)) (bigger ps) hb).graph < 
      connected_vertex_subset_count (original G u ps A len).graph := by
  let b := bigger ps
  let L := data ps
  let t := len+lengths L
  have hm' : 2 ≤ L.length := by simpa [L,data] using hm
  have hk' : L.length+1 ≤ k := by simpa [L,data] using hk
  have dom : ∀ p ∈ L, base p ≤ E A := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have h : ((j.size.choose 2 : ℕ):ℚ)+1 ≤ H A.graph A.root := by exact_mod_cast hdom j hj
    rw [choose_tri j.size (by have := j.hsize; omega)] at h
    change tri j.size ≤ H A.graph A.root-1
    linarith
  have hX : 1 ≤ E A := by
    obtain ⟨p,hp⟩ : ∃ p, p∈L := List.exists_mem_of_ne_nil L (by intro h; simp [h] at hm')
    exact (base_ge p).trans (dom p hp)
  have dd : 0 ≤ ((CycleCut1491.Word.delta b:ℤ):ℚ) := by unfold CycleCut1491.Word.delta; split <;> norm_num
  have num := strict_compression k (E A) (R A) len (CycleCut1491.Word.delta b) L
    (by exact_mod_cast hm') (by exact_mod_cast hk') (by positivity) hX dd dom
  have lo := full_lower G u ps A len (by omega) hc hdel hn hu hX
  have hLen : L.length=ps.length := by simp [L,data]
  have ht : span len ps=t+L.length := by simp [span,t,lengths,L,data,port,List.map_map,Function.comp_def]
  have hb' : b=k+CompressionNumbers1491.mass L := by simp [b,bigger,CompressionNumbers1491.mass,L,data,port,List.map_map,Function.comp_def]
  have eq := close_at_span A b t L.length hb
  have ht' : (t:ℚ)=len+(lengths L:ℚ) := by simp [t]
  have he : ((b:ℕ):ℚ)=(k:ℚ)+(CompressionNumbers1491.mass L:ℚ) := by exact_mod_cast hb'
  rw [ht',he] at eq
  rw [ht]
  exact_mod_cast eq.trans_lt (num.trans_le lo)

theorem compress {k : ℕ} (G : SimpleGraph (Fin k)) (u : Fin k) (ps : List (Branch k))
    (A : RootedGraph) (len : ℕ) (hc : G.Connected) (hdel : ∀ v : Fin k, (G.induce ({v}ᶜ : Set (Fin k))).Connected)
    (hA : valid A) (hm : 2 ≤ ps.length) (hk : ps.length+1 ≤ k)
    (hn : (ps.map Branch.site).Nodup) (hu : u ∉ ps.map Branch.site)
    (hdom : ∀ p ∈ ps, p.size.choose 2 + 1 ≤ connected_vertex_subset_count_through A.graph A.root) :
    let T := original G u ps A len
    ∃ hb : 2 ≤ bigger ps,
      let C := close (along A (span len ps)) (bigger ps) hb
      T.graph.Connected ∧ C.graph.Connected ∧ Fintype.card C.V = Fintype.card T.V ∧
      cut_vertex_count C.graph = cut_vertex_count T.graph ∧
      connected_vertex_subset_count C.graph < connected_vertex_subset_count T.graph := by
  have hb : 2 ≤ bigger ps := by unfold bigger; omega
  obtain ⟨hT,ht,ht'⟩ := original_shape G u ps A len (by omega) hc hdel hA hn hu
  obtain ⟨hC,hcsize,hccut⟩ := closing_shape A hA (span len ps) (bigger ps) hb
  exact ⟨hb,hT,hC,Nat.add_right_cancel (hcsize.trans ht.symm),hccut.trans ht'.symm,
    compare_any G u ps A len hc hdel hm hk hn hu hdom hb⟩
end CompressionFiber1491
end

theorem cut_multiroot_terminal_block_compression_arbitrary_exterior {k : ℕ} (G : SimpleGraph (Fin k)) (u : Fin k) (ps : List (TerminalCore1491.Branch k)) (A : CycleCut1491.Word.RootedGraph) (len : ℕ)
    (hc : G.Connected) (hdel : ∀ v : Fin k, (G.induce ({v}ᶜ : Set (Fin k))).Connected)
    (hA : CycleCut1491.Word.valid A) (hm : 2 ≤ ps.length) (hk : ps.length+1 ≤ k)
    (hn : (ps.map TerminalCore1491.Branch.site).Nodup) (hu : u ∉ ps.map TerminalCore1491.Branch.site)
    (hdom : ∀ p ∈ ps, p.size.choose 2 + 1 ≤ connected_vertex_subset_count_through A.graph A.root) :
    let T := cut_multiroot_core_with_terminal_paths G u ps A len
    ∃ hb : 2 ≤ TerminalCore1491.bigger ps,
      let C := CycleCut1491.Word.close (TerminalCore1491.along A (TerminalCore1491.span len ps)) (TerminalCore1491.bigger ps) hb
      T.graph.Connected ∧ C.graph.Connected ∧ Fintype.card C.V = Fintype.card T.V ∧
      cut_vertex_count C.graph = cut_vertex_count T.graph ∧
      connected_vertex_subset_count C.graph < connected_vertex_subset_count T.graph := by exact CompressionFiber1491.compress G u ps A len hc hdel hA hm hk hn hu hdom

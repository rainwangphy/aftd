import AFTD.Prelude
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.CutAntipodalBlockPathReducesToIndexedChain
import AFTD.Kb.Tcs.GraphGlueRightVertex
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.CutEndGadget
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.M

/-!
# cut_maximum_terminal_prefix_dominates_inward_fiber_of_every_branching_block

Topic: graphs   Node: 3cf682116138

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

Choose a pendant end gadget followed by bridges with maximum rooted excess. For every nonseparable core with three or more global cut vertices, the fiber facing that terminal has rooted count at least one plus the excess of every pendant terminal prefix in the graph.
-/

section
namespace CutRootTransfer1491
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

theorem induced_image {G : SimpleGraph V} {K : SimpleGraph W} (e : K ↪g G) (S : Finset W) :
    (K.induce (S:Set W)).Connected ↔ (G.induce (↑(S.map e.toEmbedding):Set V)).Connected := by
  let f (w : (S:Set W)) : (↑(S.map e.toEmbedding):Set V) := ⟨e w.val,Finset.mem_map.mpr ⟨w.val,w.property,rfl⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b he
      have eq := congrArg (fun z : (↑(S.map e.toEmbedding):Set V) => z.val) he
      exact Subtype.ext (e.injective eq)
    · intro a; obtain ⟨w,hw,he⟩ := Finset.mem_map.mp a.property; exact ⟨⟨w,hw⟩,Subtype.ext he⟩
  let iso : K.induce (S:Set W) ≃g G.induce (↑(S.map e.toEmbedding):Set V) :=
    {toEquiv := Equiv.ofBijective f bij, map_rel_iff' := by intro a b; exact e.map_rel_iff}
  exact iso.connected_iff

theorem through_spine {G : SimpleGraph V} {K : SimpleGraph W} (e : K ↪g G) (r : W)
    (L : Finset V) (hc : (G.induce (L:Set V)).Connected) (x : V) (hx : x∈L) (hr : e r∈L)
    (separate : ∀ w,e w∈L → w=r) :
    connected_vertex_subset_count_through K r ≤ connected_vertex_subset_count_through G x := by
  classical
  let f (S : Finset W) := L ∪ S.map e.toEmbedding
  let source := Finset.univ.filter (fun S : Finset W => r∈S ∧ (K.induce (S:Set W)).Connected)
  let target := Finset.univ.filter (fun S : Finset V => x∈S ∧ (G.induce (S:Set V)).Connected)
  have src (S : Finset W) : S∈source ↔ r∈S ∧ (K.induce (S:Set W)).Connected := by simp [source]
  have dst (S : Finset V) : S∈target ↔ x∈S ∧ (G.induce (S:Set V)).Connected := by simp [target]
  have lhs : connected_vertex_subset_count_through K r = source.card := by
    unfold connected_vertex_subset_count_through
    apply congrArg Finset.card
    ext S; simp [source]
  have rhs : connected_vertex_subset_count_through G x = target.card := by
    unfold connected_vertex_subset_count_through
    apply congrArg Finset.card
    ext S; simp [target]
  rw [lhs,rhs]
  apply Finset.card_le_card_of_injOn (s:=source) (t:=target) f
  · intro S hs
    obtain ⟨hrS,hS⟩ := (src S).1 hs
    apply (dst (f S)).2
    refine ⟨Finset.mem_union_left _ hx,?_⟩
    change (G.induce (↑(L∪S.map e.toEmbedding):Set V)).Connected
    rw [Finset.coe_union]
    apply SimpleGraph.induce_union_connected hc.preconnected ((induced_image e S).1 hS).preconnected
    exact ⟨e r,hr,Finset.mem_map.mpr ⟨r,hrS,rfl⟩⟩
  · intro S hs T ht he
    have recover (U : Finset W) (hU : r∈U) (w : W) : e w∈f U ↔ w∈U := by
      constructor
      · intro h; rcases Finset.mem_union.mp h with hL|hmap
        · rw [separate _ hL]; exact hU
        · obtain ⟨v,hv,hv'⟩ := Finset.mem_map.mp hmap
          exact e.injective hv' ▸ hv
      · intro h; exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨w,h,rfl⟩)
    ext w
    rw [←recover S ((src S).1 hs).1 w,he,recover T ((src T).1 ht).1 w]

theorem weakLift {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B} (f : A → B)
    (step : ∀ x y,G.Adj x y → f x=f y ∨ H.Adj (f x) (f y)) {a b : A} (p : G.Walk a b) :
    H.Reachable (f a) (f b) := by
  induction p with
  | nil => exact .refl _
  | cons ha _ ih =>
    rcases step _ _ ha with he|hh
    · rwa [he]
    · exact hh.reachable.trans ih

theorem pendant_dominates {G : SimpleGraph V} {K : SimpleGraph W} (e : K ↪g G) (r : W)
    (hg : G.Connected) (x : V) (outside : ∀ w,e w=x → w=r)
    (boundary : ∀ w, w≠r → ∀ y, G.Adj (e w) y → ∃ z,e z=y) :
    connected_vertex_subset_count_through K r ≤ connected_vertex_subset_count_through G x := by
  classical
  let outer (y : V) := ∀ w,e w=y → w=r
  let L := Finset.univ.filter outer
  have mem (y : V) : y∈L ↔ outer y := by simp [L]
  have hr : e r∈L := (mem _).2 (fun _ he => e.injective he)
  let T := (L:Set V)
  let root : T := ⟨e r,hr⟩
  let f (y : V) : T := if h:y∈L then ⟨y,h⟩ else root
  have fixed (y : T) : f y.val=y := by
    have hy : y.val∈L := y.property
    apply Subtype.ext; simp only [f,dif_pos hy]
  have cross (y z : V) (h : G.Adj y z) (hy : y∈L) (hz : z∉L) : f y=f z := by
    have bad : ¬outer z := fun he => hz ((mem _).2 he)
    change ¬∀ w,e w=z → w=r at bad
    push_neg at bad
    obtain ⟨w,hw,hwr⟩ := bad
    obtain ⟨v,hv⟩ := boundary w hwr y (hw ▸ h.symm)
    have eq := (mem _).1 hy v hv
    have rootY : y=e r := hv.symm.trans (congrArg e eq)
    apply Subtype.ext; simp only [f,dif_pos hy,dif_neg hz,root]; exact rootY
  have step (y z : V) (h : G.Adj y z) : f y=f z ∨ (G.induce T).Adj (f y) (f z) := by
    by_cases hy : y∈L
    · by_cases hz : z∈L
      · right; simp only [f,dif_pos hy,dif_pos hz]; exact h
      · exact Or.inl (cross _ _ h hy hz)
    · by_cases hz : z∈L
      · exact Or.inl (cross _ _ h.symm hz hy).symm
      · left; simp only [f,dif_neg hy,dif_neg hz]
  have hL : (G.induce T).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
    refine ⟨root,fun y => ?_⟩
    obtain ⟨p⟩ := hg root.val y.val
    have hh := weakLift f step p
    rwa [fixed root,fixed y] at hh
  exact through_spine e r L hL x ((mem _).2 outside) hr (fun w hw => (mem _).1 hw w rfl)
end CutRootTransfer1491
end

section
namespace CutRootTransfer1491
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
theorem in_fiber {G : SimpleGraph V} {K : SimpleGraph W} (e : K ↪g G) (r : W)
    (hK : K.Connected) (B : Finset V) (f : V → V)
    (cross : ∀ x y,G.Adj x y → f x≠f y → x∈B ∧ y∈B)
    (hcap : ∀ a,e a∈B → a=r) (a : W) : f (e a)=f (e r) := by
  have same {i j : W} (h : K.Adj i j) : f (e i)=f (e j) := by
    by_contra he
    have hx := cross _ _ (e.map_rel_iff.mpr h) he
    exact h.ne ((hcap i hx.1).trans (hcap j hx.2).symm)
  have path {x y : W} (p : K.Walk x y) : f (e x)=f (e y) := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (same h).trans ih
  obtain ⟨p⟩ := hK a r
  exact path p

theorem prefix_inward_count {G : SimpleGraph V} {K : SimpleGraph W} (e : K ↪g G) (r s : W)
    (hK : K.Connected) (B : Finset V) (f : V → V)
    (hm : ∀ v,f v∈B) (hf : ∀ v∈B,f v=v) (hc : ∀ u∈B,(G.induce {x | f x=u}).Connected)
    (cross : ∀ x y,G.Adj x y → f x≠f y → x∈B ∧ y∈B)
    (hcap : ∀ a,e a∈B → a=r) (boundary : ∀ w,w≠r → ∀ y,G.Adj (e w) y → ∃ z,e z=y) :
    let t := f (e s)
    connected_vertex_subset_count_through K r ≤ 
      connected_vertex_subset_count_through (G.induce {x | f x=t}) ⟨t,hf t (hm _)⟩ := by
  classical
  let u := f (e s)
  let F := {x : V // f x=u}
  have same (w : W) : f (e w)=u := (in_fiber e r hK B f cross hcap w).trans (in_fiber e r hK B f cross hcap s).symm
  let E : K ↪g G.induce {x | f x=u} :=
    {toFun:=fun w => ⟨e w,same w⟩,inj':=fun _ _ h => e.injective (congrArg Subtype.val h),
     map_rel_iff':=by intro i j; exact e.map_rel_iff}
  let t : F := ⟨u,hf _ (hm _)⟩
  apply pendant_dominates E r (hc _ (hm _)) t
  · intro w h
    have eq : e w=u := congrArg Subtype.val h
    exact hcap w (eq ▸ hm _)
  · intro w hw y h
    obtain ⟨z,hz⟩ := boundary w hw y.val h
    exact ⟨z,Subtype.ext hz⟩

theorem core_inside_or_touches_at_root {G : SimpleGraph V} {K : SimpleGraph W} (e : K ↪g G) (r : W)
    (B : Finset V) (hB : (G.induce (B:Set V)).Connected)
    (hdel : ∀v∈B,(G.induce (↑(B.erase v):Set V)).Connected)
    (boundary : ∀ w,w≠r → ∀ y,G.Adj (e w) y → ∃ z,e z=y) :
    (∀ v∈B,∃ w,e w=v) ∨ (∀ w,e w∈B → w=r) := by
  classical
  by_cases whole : ∀ v∈B,∃ w,e w=v
  · exact Or.inl whole
  · right
    push_neg at whole
    obtain ⟨y,hy,hyout⟩ := whole
    have hyr : y≠e r := fun h => hyout r h.symm
    let C := B.erase (e r)
    have hc : (G.induce (C:Set V)).Connected := by
      by_cases hh : e r∈B
      · exact hdel _ hh
      · dsimp [C]; rw [Finset.erase_eq_of_notMem hh]; exact hB
    have along {a b : (C:Set V)} (p : (G.induce (C:Set V)).Walk a b) (ha : ∃ w,e w=a.val) :
        ∃ w,e w=b.val := by
      induction p with
      | nil => exact ha
      | @cons a b c adj _ ih =>
        apply ih
        obtain ⟨w,hw⟩ := ha
        have hwr : w≠r := fun h => (Finset.mem_erase.mp a.property).1 (hw.symm.trans (congrArg e h))
        exact boundary w hwr b.val (by rw [hw]; exact adj)
    intro w hw
    by_contra hn
    have ne : e w≠e r := fun h => hn (e.injective h)
    obtain ⟨p⟩ := hc ⟨e w,Finset.mem_erase.mpr ⟨ne,hw⟩⟩ ⟨y,Finset.mem_erase.mpr ⟨hyr,hy⟩⟩
    obtain ⟨z,hz⟩ := along p ⟨w,rfl⟩
    exact hyout z hz
end CutRootTransfer1491
end

section
namespace CutRootTransfer1491
open CycleCut1491.Word

noncomputable abbrev terminalPrefix (a : ℕ) (ha : 2 ≤ a) (l : ℕ) : RootedGraph :=
  (List.replicate l bridge).foldl extend (first a ha)

theorem prefix_count (a l : ℕ) (ha : 2 ≤ a) :
    connected_vertex_subset_count_through (terminalPrefix a ha l).graph (terminalPrefix a ha l).root =
      1 + a.choose 2 + l := by
  have hh := fold_sig (first a ha) (List.replicate l bridge)
  rw [first_sig,bridges] at hh
  have h := congrArg Prod.snd hh
  change (connected_vertex_subset_count_through (terminalPrefix a ha l).graph (terminalPrefix a ha l).root : ℤ)-1=x a+l at h
  rw [Nat.choose_two_right]
  unfold x at h
  omega

theorem maximal_terminal_prefix_dominates {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (a l : ℕ) (ha : 2 ≤ a) (e : (terminalPrefix a ha l).graph ↪g G)
    (s : (terminalPrefix a ha l).V) (B : Finset V) (f : V → V)
    (hB : (G.induce (B:Set V)).Connected) (hdel : ∀v∈B,(G.induce (↑(B.erase v):Set V)).Connected)
    (hout : ∃ v∈B,∀ w,e w≠v)
    (hm : ∀ v,f v∈B) (hf : ∀ v∈B,f v=v) (hc : ∀ u∈B,(G.induce {x | f x=u}).Connected)
    (cross : ∀ x y,G.Adj x y → f x≠f y → x∈B ∧ y∈B)
    (boundary : ∀ w,w≠(terminalPrefix a ha l).root → ∀ y,G.Adj (e w) y → ∃ z,e z=y) :
    let t := f (e s)
    ∀ b : ℕ, b.choose 2 ≤ a.choose 2 + l →
      1+b.choose 2 ≤ connected_vertex_subset_count_through (G.induce {x | f x=t}) ⟨t,hf t (hm _)⟩ := by
  obtain ⟨y,hy,hyout⟩ := hout
  obtain h|cap := core_inside_or_touches_at_root e (terminalPrefix a ha l).root B hB hdel boundary
  · obtain ⟨w,hw⟩ := h y hy
    exact (hyout w hw).elim
  · have hg := (folds_valid (first a ha) (start_valid a ha).1 (List.replicate l bridge)).1.1
    have lower := prefix_inward_count e (terminalPrefix a ha l).root s hg B f hm hf hc cross cap boundary
    rw [prefix_count] at lower
    dsimp only at lower ⊢
    intro b hb
    exact le_trans (Nat.add_le_add_left hb 1) (by simpa only [Nat.add_assoc] using lower)
end CutRootTransfer1491
end

section
namespace CutRootTransfer1491
open CycleCut1491 CycleCut1491.Word
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

theorem delete_if_neighbors_together (G : SimpleGraph V) (hg : G.Connected) (r t : V) (ht : t≠r)
    (hh : ∀ y (ha : G.Adj y r), (G.induce ({r}ᶜ:Set V)).Reachable ⟨t,ht⟩ ⟨y,ha.ne⟩) :
    (G.induce ({r}ᶜ:Set V)).Connected := by
  let D := G.induce ({r}ᶜ:Set V)
  have push {x y : V} (w : G.Walk x y) (he : y=r) (hx : x≠r) : D.Reachable ⟨t,ht⟩ ⟨x,hx⟩ := by
    induction w with
    | nil => exact (hx he).elim
    | @cons a b c ha p ih =>
      by_cases hb : b=r
      · subst b; exact hh a ha
      · exact (ih he hb).trans (SimpleGraph.Adj.reachable (show D.Adj ⟨b,hb⟩ ⟨a,hx⟩ from ha.symm))
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨⟨t,ht⟩,fun x => ?_⟩
  obtain ⟨p⟩ := hg x.val r
  exact push p rfl x.property

theorem pendant_noncut {G : SimpleGraph V} {K : SimpleGraph W} (e : K ↪g G) (r w : W)
    (hg : G.Connected) (hw : w≠r) (hK : (K.induce ({w}ᶜ:Set W)).Connected)
    (boundary : ∀ a,a≠r → ∀ y,G.Adj (e a) y → ∃ z,e z=y) : e w∉cuts G := by
  apply fun hm => (mem_cuts G _).1 hm ?_
  have hr : e r ≠ e w := fun h => hw (e.injective h).symm
  apply delete_if_neighbors_together G hg (e w) (e r) hr
  intro y hy
  obtain ⟨v,rfl⟩ := boundary w hw y hy.symm
  have hv : v≠w := fun h => hy.ne (congrArg e h)
  let f : K.induce ({w}ᶜ:Set W) →g G.induce ({e w}ᶜ:Set V) :=
    {toFun := fun x => ⟨e x.val,fun h => x.property (e.injective h)⟩,
     map_rel' := fun h => e.map_rel_iff.mpr h}
  exact (hK ⟨r,Ne.symm hw⟩ ⟨v,hv⟩).map f

def Slim (T : RootedGraph) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.Connected →
    ∀ (e : T.graph ↪g G), (∀ w,w≠T.root → ∀ y,G.Adj (e w) y → ∃ z,e z=y) →
    ∀ B : Finset V, (G.induce (B:Set V)).Connected →
      (∀v∈B,(G.induce (↑(B.erase v):Set V)).Connected) →
      (∀v∈B,∃w,e w=v) → (B ∩ cuts G).card ≤ 2

theorem slim_first (a : ℕ) (ha : 2 ≤ a) : Slim (first a ha) := by
  intro V _ _ G hg e bound B _ _ contained
  classical
  have sub : B ∩ cuts G ⊆ {e (first a ha).root} := by
    intro y hy
    obtain ⟨w,rfl⟩ := contained y (Finset.mem_inter.mp hy).1
    by_cases hw : w=(first a ha).root
    · exact Finset.mem_singleton.mpr (congrArg e hw)
    · exact (pendant_noncut e (first a ha).root w hg hw ((end_good a ha).2 w hw) bound
          (Finset.mem_inter.mp hy).2).elim
  exact (Finset.card_le_card sub).trans (by simp)

noncomputable def enterLeft (T : RootedGraph) : T.graph ↪g (extend T bridge).graph where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := by
    intro a b
    change ((Sum.inl a : (extend T bridge).V) ≠ Sum.inl b ∧ (T.graph.Adj a b ∨ T.graph.Adj b a)) ↔ _
    exact ⟨fun h => h.2.elim id SimpleGraph.Adj.symm,fun h => ⟨fun he => h.ne (Sum.inl.inj he),Or.inl h⟩⟩

def tip : {v : Fin 2 // v≠0} := ⟨1,by decide⟩

theorem only_tip (w : {v : Fin 2 // v≠0}) : w=tip := by
  apply Subtype.ext; apply Fin.ext
  have hne : w.val.val≠0 := fun h => w.property (Fin.ext h)
  change w.val.val=1
  omega

theorem end_is_tip (T : RootedGraph) : (extend T bridge).root=Sum.inr tip := by
  change graph_glue_right_vertex T.root (0:Fin 2) 1=Sum.inr tip
  simp [graph_glue_right_vertex,tip]

theorem slim_extend (T : RootedGraph) (hT : Slim T) : Slim (extend T bridge) := by
  intro V _ _ G hg e bound B hc hd inside
  classical
  let f := (enterLeft T).trans e
  have oldbound (w : T.V) (hw : w≠T.root) (y : V) (hedge : G.Adj (f w) y) : ∃z,f z=y := by
    have hne : (Sum.inl w : (extend T bridge).V)≠(extend T bridge).root := by rw [end_is_tip]; intro h; cases h
    obtain ⟨z,hz⟩ := bound (Sum.inl w) hne y hedge
    cases z with
    | inl v => exact ⟨v,hz⟩
    | inr v =>
      have h : (extend T bridge).graph.Adj (Sum.inl w) (Sum.inr v) := e.map_rel_iff.mp (hz ▸ hedge)
      change _ ∧ ((w=T.root ∧ _) ∨ (w=T.root ∧ _)) at h
      exact (hw (h.2.elim And.left And.left)).elim
  obtain hin|hcap := core_inside_or_touches_at_root f T.root B hc hd oldbound
  · exact hT G hg f oldbound B hc hd hin
  · have sub : B ⊆ {f T.root,e (Sum.inr tip)} := by
      intro y hy
      obtain ⟨z,rfl⟩ := inside y hy
      cases z with
      | inl v => exact Finset.mem_insert.mpr (Or.inl (congrArg f (hcap v hy)))
      | inr v =>
        have h : v=tip := only_tip v
        subst v; simp
    exact (Finset.card_le_card (Finset.inter_subset_left.trans sub)).trans Finset.card_le_two

theorem slim_prefix (a l : ℕ) (ha : 2 ≤ a) : Slim (terminalPrefix a ha l) := by
  induction l with
  | zero => exact slim_first a ha
  | succ l ih =>
    rw [terminalPrefix,List.replicate_succ',List.foldl_append]
    exact slim_extend _ ih
end CutRootTransfer1491
end

section
namespace CutRootTransfer1491
open CycleCut1491 CycleCut1491.Word
variable {V : Type} [Fintype V] [DecidableEq V]

structure Pendant (G : SimpleGraph V) where
  gadgetOrder : ℕ
  bridgeLength : ℕ
  hsize : 2 ≤ gadgetOrder
  embedding : (terminalPrefix gadgetOrder hsize bridgeLength).graph ↪g G
  boundary : ∀ w,w≠(terminalPrefix gadgetOrder hsize bridgeLength).root →
    ∀ y,G.Adj (embedding w) y → ∃ z,embedding z=y

def score {G : SimpleGraph V} (P : Pendant G) : ℕ := P.gadgetOrder.choose 2+P.bridgeLength

theorem maximum_prefix (G : SimpleGraph V) (existsP : Nonempty (Pendant G)) :
    ∃ P : Pendant G,∀ Q : Pendant G, score Q ≤ score P := by
  classical
  let n := Fintype.card V
  let bound := n.choose 2+n
  let value (z : ℕ) := ∃ P : Pendant G, score P=z
  have small (P : Pendant G) : score P ≤ bound := by
    have hh := Fintype.card_le_of_injective _ P.embedding.injective
    have ht := fold_size (first P.gadgetOrder P.hsize) (List.replicate P.bridgeLength bridge)
    simp only [List.length_replicate,mass_bridges,add_zero] at ht
    change Fintype.card (terminalPrefix P.gadgetOrder P.hsize P.bridgeLength).V = Fintype.card (Fin P.gadgetOrder)+P.bridgeLength at ht
    rw [Fintype.card_fin] at ht
    change Fintype.card (terminalPrefix P.gadgetOrder P.hsize P.bridgeLength).V ≤ n at hh
    rw [ht] at hh
    exact Nat.add_le_add (Nat.choose_le_choose 2 (by omega : P.gadgetOrder ≤ n)) (by omega)
  obtain ⟨P⟩ := existsP
  obtain ⟨M,hM⟩ := Nat.findGreatest_spec (P:=value) (small P) (show value (score P) from ⟨P,rfl⟩)
  refine ⟨M,fun Q => ?_⟩
  rw [hM]
  exact Nat.le_findGreatest (P:=value) (small Q) ⟨Q,rfl⟩

theorem heavy_core_inward_dominates (G : SimpleGraph V) (hg : G.Connected) (P : Pendant G)
    (B : Finset V) (f : V → V) (hcard : 3 ≤ (B ∩ cuts G).card)
    (hB : (G.induce (B:Set V)).Connected) (hdel : ∀v∈B,(G.induce (↑(B.erase v):Set V)).Connected)
    (hm : ∀ v,f v∈B) (hf : ∀ v∈B,f v=v) (hc : ∀ u∈B,(G.induce {x | f x=u}).Connected)
    (cross : ∀ x y,G.Adj x y → f x≠f y → x∈B ∧ y∈B) :
    let t := f (P.embedding (terminalPrefix P.gadgetOrder P.hsize P.bridgeLength).root)
    1+score P ≤ connected_vertex_subset_count_through (G.induce {x | f x=t}) ⟨t,hf t (hm _)⟩ := by
  let T := terminalPrefix P.gadgetOrder P.hsize P.bridgeLength
  have cap : ∀w,P.embedding w∈B → w=T.root := by
    obtain inside|touch := core_inside_or_touches_at_root P.embedding T.root B hB hdel P.boundary
    · have h := slim_prefix P.gadgetOrder P.bridgeLength P.hsize G hg P.embedding P.boundary B hB hdel inside
      omega
    · exact touch
  have hT := (folds_valid (first P.gadgetOrder P.hsize) (start_valid P.gadgetOrder P.hsize).1
    (List.replicate P.bridgeLength bridge)).1.1
  have lower := prefix_inward_count P.embedding T.root T.root hT B f hm hf hc cross cap P.boundary
  rw [prefix_count] at lower
  simpa only [score,Nat.add_assoc] using lower
end CutRootTransfer1491
end

section
namespace CutRootTransfer1491
open CycleCut1491 CycleCut1491.Word
variable {V : Type} [Fintype V] [DecidableEq V]

theorem selected_prefix (G : SimpleGraph V) (hg : G.Connected) (hP : Nonempty (Pendant G)) :
    ∃ P : Pendant G, (∀ Q : Pendant G, score Q ≤ score P) ∧
      ∀ (B : Finset V) (f : V → V), 3 ≤ (B ∩ cuts G).card →
        (G.induce (B:Set V)).Connected → (∀v∈B,(G.induce (↑(B.erase v):Set V)).Connected) →
        ∀ (hm : ∀ v,f v∈B) (hf : ∀ v∈B,f v=v), (∀u∈B,(G.induce {x | f x=u}).Connected) →
        (∀x y,G.Adj x y → f x≠f y → x∈B ∧ y∈B) →
        let t := f (P.embedding (terminalPrefix P.gadgetOrder P.hsize P.bridgeLength).root)
        ∀ Q : Pendant G, 1+score Q ≤ 
          connected_vertex_subset_count_through (G.induce {x | f x=t}) ⟨t,hf t (hm _)⟩ := by
  obtain ⟨P,hP⟩ := maximum_prefix G hP
  refine ⟨P,hP,?_⟩
  intro B f hcard hB hd hm hf hc hx
  dsimp only
  intro Q
  exact (Nat.add_le_add_left (hP Q) 1).trans (heavy_core_inward_dominates G hg P B f hcard hB hd hm hf hc hx)
end CutRootTransfer1491
end

theorem cut_maximum_terminal_prefix_dominates_inward_fiber_of_every_branching_block {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hg : G.Connected) (hP : Nonempty (CutRootTransfer1491.Pendant G)) :
    ∃ P : CutRootTransfer1491.Pendant G, (∀ Q : CutRootTransfer1491.Pendant G, CutRootTransfer1491.score Q ≤ CutRootTransfer1491.score P) ∧
      ∀ (B : Finset V) (f : V → V), 3 ≤ (B ∩ CycleCut1491.cuts G).card →
        (G.induce (B:Set V)).Connected → (∀v∈B,(G.induce (↑(B.erase v):Set V)).Connected) →
        ∀ (hm : ∀ v,f v∈B) (hf : ∀ v∈B,f v=v), (∀u∈B,(G.induce {x | f x=u}).Connected) →
        (∀x y,G.Adj x y → f x≠f y → x∈B ∧ y∈B) →
        let t := f (P.embedding (CutRootTransfer1491.terminalPrefix P.gadgetOrder P.hsize P.bridgeLength).root)
        ∀ Q : CutRootTransfer1491.Pendant G, 1+CutRootTransfer1491.score Q ≤ 
          connected_vertex_subset_count_through (G.induce {x | f x=t}) ⟨t,hf t (hm _)⟩ := by exact CutRootTransfer1491.selected_prefix G hg hP

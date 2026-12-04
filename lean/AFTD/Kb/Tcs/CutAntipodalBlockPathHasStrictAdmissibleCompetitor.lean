import AFTD.Prelude
import AFTD.Kb.Tcs.CutAntipodalBlockPathReducesToIndexedChain
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.CutVertexCount
import AFTD.Kb.Tcs.GlueVertexCardAddOne
import AFTD.Kb.Tcs.GraphGlueRootedSetConnectedIff
import AFTD.Kb.Tcs.GraphGlueConnectedSetCrossesRoot
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.GraphGlueRightVertex
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.CutEndGadget
import AFTD.Kb.Tcs.V

/-!
# cut_antipodal_block_path_has_strict_admissible_competitor

Topic: graphs   Node: a1b96a02b098

Provenance: helper lemma. Structural reduction for Conjecture 1, arXiv:2612.00029, section 8.4.

A path with any nonbridge internal antipodal block admits a connected pure-bridge competitor with exactly the same number of vertices and cut vertices, and strictly fewer connected induced sets.
-/

section
namespace CycleCut1491
noncomputable def cuts {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => ¬ (G.induce ({v}ᶜ : Set V)).Connected)

@[simp] theorem mem_cuts {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    v∈cuts G ↔ ¬(G.induce ({v}ᶜ : Set V)).Connected := by classical simp [cuts]

theorem full_iff {V : Type*} (G : SimpleGraph V) : (G.induce Set.univ).Connected ↔ G.Connected :=
  G.induceUnivIso.connected_iff

theorem join_conn {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) (hH : H.Connected) (hK : K.Connected) :
    (graph_glue_at_root H K x r).Connected := by
  apply (full_iff _).mp
  apply (graph_glue_rooted_set_connected_iff H K x r Set.univ (Set.mem_univ _)).2
  exact ⟨(full_iff H).mpr hH,(full_iff K).mpr hK⟩

theorem glued_cuts {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (hH : H.Connected) (hK : K.Connected) (hu : ∃u : V,u≠x) (hv : ∃v : W,v≠r)
    (haway : ∀v : W, v≠r → (K.induce ({v}ᶜ : Set W)).Connected) :
    cuts (graph_glue_at_root H K x r) = (insert x ((cuts H).erase x)).map Function.Embedding.inl := by
  classical
  ext z
  cases z with
  | inl u =>
    by_cases he : u=x
    · subst u
      have hcut : Sum.inl x ∈ cuts (graph_glue_at_root H K x r) := by
        rw [mem_cuts]
        intro hc
        obtain ⟨u,hu⟩ := hu
        obtain ⟨v,hv⟩ := hv
        have hbad := graph_glue_connected_set_crosses_root H K x r _ hc u ⟨v,hv⟩
          (by simpa using hu) (by simp)
        simpa using hbad
      exact iff_of_true hcut ((Finset.mem_map' Function.Embedding.inl).2 (Finset.mem_insert_self _ _))
    · have hx : Sum.inl x ∈ ({Sum.inl u}ᶜ : Set (V ⊕ {z : W // z≠r})) := by simp [Ne.symm he]
      have hsplit := graph_glue_rooted_set_connected_iff H K x r _ hx
      have hl : {v : V | Sum.inl v ∈ ({Sum.inl u}ᶜ : Set (V ⊕ {z : W // z≠r}))}={u}ᶜ := by ext; simp
      have hr : {v : W | graph_glue_right_vertex x r v ∈ ({Sum.inl u}ᶜ : Set (V ⊕ {z : W // z≠r}))}=Set.univ := by
        ext v
        by_cases h : v=r <;> simp [h,graph_glue_right_vertex,Ne.symm he]
      rw [hl,hr,full_iff] at hsplit
      rw [show (Sum.inl u : V ⊕ {v : W // v≠r}) ∈ _ ↔ u∈insert x ((cuts H).erase x) from Finset.mem_map' Function.Embedding.inl]
      simpa [mem_cuts,he,hK] using not_congr hsplit
  | inr v =>
    have hx : Sum.inl x ∈ ({Sum.inr v}ᶜ : Set (V ⊕ {z : W // z≠r})) := by simp
    have hsplit := graph_glue_rooted_set_connected_iff H K x r _ hx
    have hl : {u : V | Sum.inl u ∈ ({Sum.inr v}ᶜ : Set (V ⊕ {z : W // z≠r}))}=Set.univ := by ext; simp
    have hr : {u : W | graph_glue_right_vertex x r u ∈ ({Sum.inr v}ᶜ : Set (V ⊕ {z : W // z≠r}))}={v.val}ᶜ := by
      ext u
      by_cases h : u=r
      · subst u; simp [graph_glue_right_vertex,Ne.symm v.property]
      · simp [graph_glue_right_vertex,h,Subtype.ext_iff]
    rw [hl,hr,full_iff] at hsplit
    have hconn := hsplit.mpr ⟨hH,haway v.val v.property⟩
    simp [mem_cuts,hconn,Function.Embedding.inl]

theorem cycle_good (n : ℕ) (hn : 2 ≤ n) : (SimpleGraph.cycleGraph n).Connected ∧
    ∀v : Fin n, v ≠ ⟨0,by omega⟩ →
      ((SimpleGraph.cycleGraph n).induce ({v}ᶜ : Set (Fin n))).Connected := by
  constructor
  · apply (full_iff _).mp
    have hc := all_conn hn
    rw [Finset.coe_univ] at hc
    exact hc
  · intro v hv
    have hp : (v,v) ∈ pairs n := (mem_pairs _).2 ⟨by
      change 0<v.val
      by_contra! h
      exact hv (Fin.ext (by change v.val=0; omega)),le_rfl⟩
    have he : (((band (v,v))ᶜ : Finset (Fin n)) : Set (Fin n)) = {v}ᶜ := by
      ext t
      simp only [Finset.mem_coe,Finset.mem_compl,mem_band,Set.mem_compl_iff,Set.mem_singleton_iff]
      exact not_congr ⟨fun ht => Fin.ext (by omega),fun h => by subst t; exact ⟨le_rfl,le_rfl⟩⟩
    rw [←he]
    exact complement_conn hn (v,v) hp

theorem end_good (n : ℕ) (hn : 2 ≤ n) : (cut_end_gadget n hn).Connected ∧
    ∀v : Fin n, v ≠ ⟨0,by omega⟩ →
      ((cut_end_gadget n hn).induce ({v}ᶜ : Set (Fin n))).Connected := by
  by_cases h : n=3
  · subst n
    simp only [cut_end_gadget,if_true]
    constructor
    · apply (full_iff _).mp
      have hc := (star_iff (0 : Fin 3) Finset.univ).2 (Or.inl (Finset.mem_univ _))
      rw [Finset.coe_univ] at hc
      exact hc
    · intro v hv
      have hh : (0 : Fin 3) ≠ v := Ne.symm hv
      have hc := (star_iff (0 : Fin 3) ({v} : Finset (Fin 3))ᶜ).2 (Or.inl (by simp [hh]))
      rw [Finset.coe_compl,Finset.coe_singleton] at hc
      exact hc
  · simpa [cut_end_gadget,h] using cycle_good n hn
end CycleCut1491
end

section
namespace CycleCut1491.Word
def valid (R : RootedGraph) : Prop := R.graph.Connected ∧ ∃u : R.V, u≠R.root
noncomputable def away (R : RootedGraph) : ℕ := ((cuts R.graph).erase R.root).card

theorem start_valid (a : ℕ) (ha : 2 ≤ a) : valid (first a ha) ∧ away (first a ha)=0 := by
  have h := end_good a ha
  constructor
  · exact ⟨h.1,⟨⟨1,by omega⟩,fun he => by have := congrArg Fin.val he; change 1=0 at this; omega⟩⟩
  · unfold away
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hh := Finset.mem_erase.mp hv
    exact ((mem_cuts _ _).mp hh.2) (h.2 v hh.1)

theorem step_valid (R : RootedGraph) (hR : valid R) (k : Block) :
    valid (extend R k) ∧ away (extend R k)=away R+1 := by
  let z : Fin k.val := ⟨0,by have := k.property; omega⟩
  let d : Fin k.val := ⟨k.val/2,by have := k.property; omega⟩
  have hd : d≠z := by
    intro he
    have hv := congrArg Fin.val he
    change k.val/2=0 at hv
    have := k.property
    omega
  have hg := cycle_good k k.property
  have hc := glued_cuts R.graph (SimpleGraph.cycleGraph k) R.root z hR.1 hg.1 hR.2 ⟨d,hd⟩ hg.2
  constructor
  · constructor
    · exact join_conn _ _ _ _ hR.1 hg.1
    · refine ⟨Sum.inl R.root,?_⟩
      change Sum.inl R.root ≠ graph_glue_right_vertex R.root z d
      simp [graph_glue_right_vertex,hd]
  · change ((cuts (graph_glue_at_root R.graph (SimpleGraph.cycleGraph k) R.root z)).erase
      (graph_glue_right_vertex R.root z d)).card = _
    rw [hc]
    have hnot : graph_glue_right_vertex R.root z d ∉
        (insert R.root ((cuts R.graph).erase R.root)).map Function.Embedding.inl := by
      intro hmem
      obtain ⟨u,_,he⟩ := Finset.mem_map.mp hmem
      change Sum.inl u = graph_glue_right_vertex R.root z d at he
      simp [graph_glue_right_vertex,hd] at he
    rw [Finset.erase_eq_of_notMem hnot,Finset.card_map,Finset.card_insert_of_notMem (Finset.notMem_erase _ _)]
    rfl

theorem folds_valid (R : RootedGraph) (hR : valid R) (w : List Block) :
    valid (w.foldl extend R) ∧ away (w.foldl extend R)=away R+w.length := by
  induction w generalizing R with
  | nil => simpa using hR
  | cons k w ih =>
    obtain ⟨h1,h2⟩ := step_valid R hR k
    obtain ⟨hg,hn⟩ := ih (extend R k) h1
    refine ⟨hg,?_⟩
    simp only [List.foldl_cons,List.length_cons,hn,h2]
    omega

theorem path_cuts (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (w : List Block) :
    (graphPath a b ha hb w).graph.Connected ∧
      cut_vertex_count (graphPath a b ha hb w).graph = w.length+1 := by
  let R := w.foldl extend (first a ha)
  have hstart := start_valid a ha
  have hR := folds_valid (first a ha) hstart.1 w
  have hR' : valid R := hR.1
  have haway : away R=w.length := by simpa [R,hstart.2] using hR.2
  have hg := end_good b hb
  let z : Fin b := ⟨0,by omega⟩
  have hn : ∃v : Fin b, v≠z := ⟨⟨1,by omega⟩,by intro he; have := congrArg Fin.val he; change 1=0 at this; omega⟩
  have hc := glued_cuts R.graph (cut_end_gadget b hb) R.root z hR'.1 hg.1 hR'.2 hn hg.2
  constructor
  · exact join_conn _ _ _ _ hR'.1 hg.1
  · change (cuts (graph_glue_at_root R.graph (cut_end_gadget b hb) R.root z)).card = _
    rw [hc,Finset.card_map,Finset.card_insert_of_notMem (Finset.notMem_erase _ _)]
    exact congrArg (·+1) haway

theorem fold_size (R : RootedGraph) (w : List Block) :
    Fintype.card (w.foldl extend R).V = Fintype.card R.V+w.length+mass w := by
  induction w generalizing R with
  | nil => rfl
  | cons k w ih =>
    have he := glue_vertex_card_add_one (V:=R.V) (⟨0,by have := k.property; omega⟩ : Fin k.val)
    change Fintype.card (extend R k).V+1=Fintype.card R.V+Fintype.card (Fin k.val) at he
    rw [Fintype.card_fin] at he
    calc
      _ = Fintype.card (extend R k).V+w.length+mass w := ih _
      _ = _ := by
        have ar (S P k L M : ℕ) (hk : 2≤k) (h : S+1=P+k) :
            S+L+M=P+(L+1)+(k-2+M) := by omega
        exact ar _ _ _ _ _ k.property he

theorem path_size (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (w : List Block) :
    Fintype.card (graphPath a b ha hb w).V+1=a+b+w.length+mass w := by
  let R := w.foldl extend (first a ha)
  have he := glue_vertex_card_add_one (V:=R.V) (⟨0,by omega⟩ : Fin b)
  change Fintype.card (graphPath a b ha hb w).V+1=Fintype.card R.V+Fintype.card (Fin b) at he
  have hf := fold_size (first a ha) w
  change Fintype.card R.V=Fintype.card (Fin a)+w.length+mass w at hf
  rw [Fintype.card_fin] at he hf
  omega

theorem path_strict_competitor (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (w : List Block)
    (hasBead : ∃k∈w,3 ≤ k.val) :
    let G := graphPath a b ha hb w
    ∃ (a' b' : ℕ) (ha' : 2 ≤ a') (hb' : 2 ≤ b'),
      let H := graphPath a' b' ha' hb' (List.replicate w.length bridge)
      G.graph.Connected ∧ H.graph.Connected ∧ Fintype.card H.V=Fintype.card G.V ∧
        cut_vertex_count H.graph=cut_vertex_count G.graph ∧
        connected_vertex_subset_count H.graph < connected_vertex_subset_count G.graph := by
  obtain ⟨a',b',ha',hb',hs,_,hh⟩ := eliminate a b ha hb w
  refine ⟨a',b',ha',hb',?_⟩
  dsimp only
  have h1 := path_cuts a b ha hb w
  have h2 := path_cuts a' b' ha' hb' (List.replicate w.length bridge)
  have hs1 := path_size a b ha hb w
  have hs2 := path_size a' b' ha' hb' (List.replicate w.length bridge)
  simp only [List.length_replicate,mass_bridges,add_zero] at h2 hs2
  refine ⟨h1.1,h2.1,Nat.add_right_cancel (hs2.trans (Eq.trans (by omega) hs1.symm)),h2.2.trans h1.2.symm,?_⟩
  have ht := hh hasBead
  rw [←graph_obj a b ha hb w,←graph_obj a' b' ha' hb'] at ht
  exact_mod_cast ht
end CycleCut1491.Word
end

theorem cut_antipodal_block_path_has_strict_admissible_competitor (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (w : List {k : ℕ // 2≤k})
    (hasBead : ∃k∈w,3 ≤ k.val) :
    let G := cut_antipodal_block_path a b ha hb w
    ∃ (a' b' : ℕ) (ha' : 2 ≤ a') (hb' : 2 ≤ b'),
      let H := cut_antipodal_block_path a' b' ha' hb' (List.replicate w.length (⟨2,by decide⟩ : {k : ℕ // 2≤k}))
      G.graph.Connected ∧ H.graph.Connected ∧ Fintype.card H.V=Fintype.card G.V ∧
        cut_vertex_count H.graph=cut_vertex_count G.graph ∧
        connected_vertex_subset_count H.graph < connected_vertex_subset_count G.graph := by exact CycleCut1491.Word.path_strict_competitor a b ha hb w hasBead

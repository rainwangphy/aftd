import AFTD.Prelude
import AFTD.Kb.Tcs.CutVertexSplitPreservingConnectedMarkedSet
import AFTD.Kb.Tcs.CutTerminalCorePresentationFromIntrinsicFibers
import AFTD.Kb.Tcs.CutStrictCompetitorTransfersToFin
import AFTD.Kb.Tcs.GraphGlueCutVertexCountGeneral
import AFTD.Kb.Tcs.CutSymmetricBlocksMiddleJunctionNotRootMinimum
import AFTD.Kb.Tcs.CycleGraphRootedConnectedVertexSubsetCount
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.GraphRootRehangConnectedSetDifference
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.CutVertexSeparatesIntoTwoSmallerRootedGraphs
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwoPos
import AFTD.Kb.Tcs.GraphIsoInducedConnectedIff
import AFTD.Kb.Tcs.CutVertexCount
import AFTD.Kb.Tcs.GraphGlueRootedSetConnectedIff
import AFTD.Kb.Tcs.GraphGlueRightVertex
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Support

/-!
# cut_minimizer_two_cyclic_two_port_blocks_exclude_any_third_block

Topic: graphs   Node: b0d25277b164

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

In a minimizer, if two distinct cycle blocks (bridges included) each contain exactly two global cut vertices and share a cut, then there is no third block at their common vertex. The actual graph decomposes into the two wings and a rooted remainder; every nontrivial remainder admits a strict reattachment at fixed order and cut count.
-/

section
namespace CutWingCore1491
open CutSeparator1491
open CycleCut1491 CycleCut1491.Word
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def Nonseparable (G : SimpleGraph V) (U : Finset V) : Prop :=
  2 ≤ U.card ∧ (G.induce (U:Set V)).Connected ∧ ∀ x∈U, (G.induce (↑(U.erase x):Set V)).Connected

structure Fibers (G : SimpleGraph V) where
  core : Finset V
  block : Nonseparable G core
  root : V → V
  root_mem : ∀ x, root x∈core
  fixes : ∀ x∈core, root x=x
  cross : ∀ x y, G.Adj x y → root x≠root y → x∈core ∧ y∈core

def valEmb (S : Finset V) : R S ↪ V := ⟨Subtype.val,Subtype.val_injective⟩

def lift (S U : Finset V) : Finset (R S) := Finset.univ.filter (fun x : R S => x.val∈U)

theorem mem_lift (S U : Finset V) (x : R S) : x∈lift S U ↔ x.val∈U := by simp [lift]

theorem restore (S U : Finset V) (hd : Disjoint S U) : (lift S U).map (valEmb S)=U := by
  ext v
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp h
    exact (mem_lift _ _ _).1 hx
  · intro h
    let x : R S := ⟨v,fun hv => Finset.disjoint_left.mp hd hv h⟩
    exact Finset.mem_map.mpr ⟨x,(mem_lift _ _ _).2 h,rfl⟩

theorem push_connected (G : SimpleGraph V) (S : Finset V) (T : Finset (R S)) :
    ((G.induce {x | x∉S}).induce (T:Set (R S))).Connected ↔
      (G.induce (↑(T.map (valEmb S)):Set V)).Connected := by
  let f (t : (T:Set (R S))) : (↑(T.map (valEmb S)):Set V) :=
    ⟨t.val.val,Finset.mem_map.mpr ⟨t.val,t.property,rfl⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b h
      have eq := congrArg (fun z : (↑(T.map (valEmb S)):Set V) => z.val) h
      exact Subtype.ext (Subtype.ext eq)
    · intro t
      obtain ⟨x,hx,he⟩ := Finset.mem_map.mp t.property
      exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  let iso : ((G.induce {x | x∉S}).induce (T:Set (R S))) ≃g
      (G.induce (↑(T.map (valEmb S)):Set V)) :=
    {toEquiv := Equiv.ofBijective f bij, map_rel_iff' := by intro _ _; rfl}
  exact iso.connected_iff

theorem push_block (G : SimpleGraph V) (S : Finset V) (T : Finset (R S)) :
    Nonseparable (G.induce {x | x∉S}) T ↔ Nonseparable G (T.map (valEmb S)) := by
  have eq (t : R S) : (T.erase t).map (valEmb S)=(T.map (valEmb S)).erase t.val := by
    exact Finset.map_erase _ _ _
  constructor
  · rintro ⟨hcard,hc,hd⟩
    refine ⟨by simpa only [Finset.card_map] using hcard,(push_connected _ _ _).mp hc,?_⟩
    intro v hv
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hv
    change (G.induce (↑((T.map (valEmb S)).erase t.val):Set V)).Connected
    rw [←eq t]
    exact (push_connected _ _ _).mp (hd t ht)
  · rintro ⟨hcard,hc,hd⟩
    refine ⟨by simpa only [Finset.card_map] using hcard,(push_connected _ _ _).mpr hc,?_⟩
    intro t ht
    apply (push_connected _ _ _).mpr
    rw [eq]
    exact hd _ (Finset.mem_map.mpr ⟨t,ht,rfl⟩)

theorem identity_fibers (G : SimpleGraph V) (hg : G.Connected) (hn : 2 ≤ Fintype.card V)
    (hd : ∀ r:V, (G.induce ({r}ᶜ:Set V)).Connected) : ∃ D : Fibers G, D.core=Finset.univ := by
  classical
  have block : Nonseparable G Finset.univ := by
    refine ⟨by simpa using hn,?_,?_⟩
    · rw [Finset.coe_univ]; exact G.induceUnivIso.connected_iff.mpr hg
    · intro x _
      have e : (↑(Finset.univ.erase x):Set V)=({x}ᶜ:Set V) := by ext; simp
      rw [e]; exact hd x
  exact ⟨⟨Finset.univ,block,id,by simp,by simp,by simp⟩,rfl⟩
end CutWingCore1491
end

section
namespace CutWingCore1491
open CutSeparator1491
open CycleCut1491 CycleCut1491.Word
variable {V : Type} [Fintype V] [DecidableEq V]

theorem grow (G : SimpleGraph V) (S : Finset V) (r : V) (hr : r∉S)
    (sep : ∀ x ∈ S, ∀ y, y≠r → y ∉ S → ¬ G.Adj x y)
    (D : Fibers (G.induce {x | x∉S})) : ∃ E : Fibers G, E.core=D.core.map (valEmb S) := by
  classical
  let Rr : R S := ⟨r,hr⟩
  let f (v : V) : R S := if h:v∈S then Rr else ⟨v,h⟩
  let label (v : V) := (D.root (f v)).val
  have fstay (v : R S) : f v.val=v := by simp [f,v.property]
  have fcut (v : V) (hv : v∈S) : f v=Rr := by simp [f,hv]
  have trunk : f r=Rr := fstay Rr
  have embedded (z : R S) (h : z∈D.core) : z.val∈D.core.map (valEmb S) :=
    Finset.mem_map.mpr ⟨z,h,rfl⟩
  have outside (x y : V) (hx : x∈S) (hy : y∉S) (h : G.Adj x y) : y=r := by
    by_contra hne; exact sep x hx y hne hy h
  refine ⟨⟨D.core.map (valEmb S),(push_block G S D.core).mp D.block,label,?_,?_,?_⟩,rfl⟩
  · intro v; exact embedded _ (D.root_mem _)
  · intro v hv
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hv
    change (D.root (f z.val)).val=z.val
    rw [fstay,D.fixes _ hz]
  · intro x y h hne
    have neq : f x≠f y := fun e => hne (congrArg (fun z : R S => (D.root z).val) e)
    by_cases hx : x∈S
    · rw [fcut _ hx] at neq
      by_cases hy : y∈S
      · exact (neq (fcut _ hy).symm).elim
      · exact (neq (by rw [outside x y hx hy h,trunk])).elim
    · by_cases hy : y∈S
      · exact (neq (by rw [outside y x hy hx h.symm,trunk,fcut _ hy])).elim
      · let a : R S := ⟨x,hx⟩
        let b : R S := ⟨y,hy⟩
        have he : D.root a≠D.root b := by
          intro e; apply hne
          change (D.root (f a.val)).val=(D.root (f b.val)).val
          rw [fstay,fstay,e]
        have hh := D.cross a b h he
        exact ⟨embedded a hh.1,embedded b hh.2⟩

theorem extends_to_fibers {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hg : G.Connected) (U : Finset V) (hU : Nonseparable G U) :
    ∃ E : Fibers G, U⊆E.core := by
  classical
  by_cases hd : ∀r:V,(G.induce ({r}ᶜ:Set V)).Connected
  · have hn := hU.1.trans (Finset.card_le_univ U)
    obtain ⟨D,e⟩ := identity_fibers G hg hn hd
    exact ⟨D,e ▸ Finset.subset_univ _⟩
  · push_neg at hd
    obtain ⟨r,hcut⟩ := hd
    have hdel : (G.induce (↑(U.erase r) : Set V)).Connected := by
      by_cases hh : r∈U
      · exact hU.2.2 r hh
      · rw [Finset.erase_eq_of_notMem hh]; exact hU.2.1
    have hu : (U.erase r).Nonempty := by
      have hh := hU.1
      apply Finset.card_pos.mp
      by_cases h : r∈U
      · rw [Finset.card_erase_of_mem h]; omega
      · rw [Finset.erase_eq_of_notMem h]; omega
    obtain ⟨S,hr,⟨a,ha⟩,hdis,_,hsep⟩ := protected_shores G r (U.erase r) hu (Finset.notMem_erase _ _) hdel hcut
    have hSU : Disjoint S U := Finset.disjoint_left.mpr (fun x hx hxU =>
      Finset.disjoint_left.mp hdis hx (Finset.mem_erase.mpr ⟨(fun h => hr (h ▸ hx)),hxU⟩))
    let H := legr G S r
    let K := regr G S r hr
    obtain ⟨e⟩ := glue_iso G S r hr hsep
    have hh := (graph_glue_rooted_set_connected_iff H.graph K.graph H.root K.root Set.univ (by trivial)).1
      ((full_iff _).2 (e.connected_iff.mpr hg))
    have hK : (G.induce {x | x∉S}).Connected := (full_iff K.graph).1 hh.2
    have hrestore := restore S U hSU
    have hlift : Nonseparable (G.induce {x | x∉S}) (lift S U) :=
      (push_block G S (lift S U)).mpr (hrestore.symm ▸ hU)
    have hlt : Fintype.card (R S) < Fintype.card V := Fintype.card_subtype_lt (p:=fun x => x∉S) (not_not.mpr ha)
    obtain ⟨D,hD⟩ := extends_to_fibers (G.induce {x | x∉S}) hK (lift S U) hlift
    obtain ⟨E,hE⟩ := grow G S r hr hsep D
    refine ⟨E,?_⟩
    rw [hE,←hrestore]
    exact Finset.map_subset_map.mpr hD
termination_by Fintype.card V
decreasing_by exact hlt

theorem maximal_fibers (G : SimpleGraph V) (hg : G.Connected) (U : Finset V) (hU : Nonseparable G U)
    (hmax : ∀ B : Finset V, U⊆B → Nonseparable G B → B=U) :
    ∃ label : V → V, (∀ v, label v∈U) ∧ (∀ v∈U,label v=v) ∧
      ∀ v w, G.Adj v w → label v≠label w → v∈U ∧ w∈U := by
  obtain ⟨E,hE⟩ := extends_to_fibers G hg U hU
  have he := hmax E.core hE E.block
  exact ⟨E.root,he ▸ E.root_mem,he ▸ E.fixes,he ▸ E.cross⟩
end CutWingCore1491
end

section
namespace CutWingCore1491
open CutSeparator1491
variable {V : Type} [Fintype V] [DecidableEq V]
theorem weak_path {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B} (f : A → B)
    (h : ∀ x y, G.Adj x y → f x=f y ∨ H.Adj (f x) (f y)) {a b : A} (p : G.Walk a b) :
    H.Reachable (f a) (f b) := by
  induction p with
  | nil => exact .refl _
  | cons ha _ ih =>
    rcases h _ _ ha with he|hb
    · rwa [he]
    · exact hb.reachable.trans ih

theorem fiber_connected (G : SimpleGraph V) (hg : G.Connected) (U : Finset V) (label : V → V)
    (fixed : ∀ v∈U, label v=v) (cross : ∀ x y, G.Adj x y → label x≠label y → x∈U ∧ y∈U)
    (u : V) (hu : u∈U) : (G.induce {x | label x=u}).Connected := by
  classical
  let F := {x : V // label x=u}
  let root : F := ⟨u,fixed u hu⟩
  let f (x : V) : F := if h:label x=u then ⟨x,h⟩ else root
  have left (x y : V) (h : G.Adj x y) (hx : label x=u) (hy : label y≠u) : f x=f y := by
    have neq : label x≠label y := fun e => hy (e ▸ hx)
    have hxu : x=u := (fixed x (cross x y h neq).1).symm.trans hx
    apply Subtype.ext; simp only [f,dif_pos hx,dif_neg hy,root]; exact hxu
  have step (x y : V) (ha : G.Adj x y) : f x=f y ∨ (G.induce {x | label x=u}).Adj (f x) (f y) := by
    by_cases hx : label x=u
    · by_cases hy : label y=u
      · right; simp only [f,dif_pos hx,dif_pos hy]; exact ha
      · left; exact left x y ha hx hy
    · by_cases hy : label y=u
      · left; exact (left y x ha.symm hy hx).symm
      · left; simp only [f,dif_neg hx,dif_neg hy]
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨root,fun v => ?_⟩
  obtain ⟨p⟩ := hg u v.val
  have hh := weak_path f step p
  have hv : label v.val=u := v.property
  have h1 : f u=root := by apply Subtype.ext; simp only [f,dif_pos (fixed u hu),root]
  have h2 : f v.val=v := by apply Subtype.ext; simp only [f,dif_pos hv]
  rw [h1,h2] at hh
  exact hh

theorem maximal_connected_fibers (G : SimpleGraph V) (hg : G.Connected) (B : Finset V)
    (hB : Nonseparable G B) (hmax : ∀ D : Finset V, B⊆D → Nonseparable G D → D=B) :
    ∃ label : V → V, (∀ x, label x∈B) ∧ (∀ u∈B,label u=u) ∧
      (∀ u∈B,(G.induce {x | label x=u}).Connected) ∧
      (∀ x y, G.Adj x y → label x≠label y → x∈B ∧ y∈B) := by
  obtain ⟨label,hmem,hfix,hcross⟩ := maximal_fibers G hg B hB hmax
  exact ⟨label,hmem,hfix,fiber_connected G hg B label hfix hcross,hcross⟩

theorem outside_component_has_unique_port (G : SimpleGraph V) (hg : G.Connected) (B : Finset V)
    (hB : Nonseparable G B) (hmax : ∀ D : Finset V, B⊆D → Nonseparable G D → D=B)
    (x y : V) (hx : x∉B) (hy : y∉B) (p : (G.induce ((B:Set V)ᶜ)).Reachable ⟨x,hx⟩ ⟨y,hy⟩)
    (u v : V) (hu : u∈B) (hv : v∈B) (hux : G.Adj u x) (hvy : G.Adj v y) : u=v := by
  obtain ⟨f,_,fixed,cross⟩ := maximal_fibers G hg B hB hmax
  have inside (a b : ((B:Set V)ᶜ : Set V)) (h : (G.induce ((B:Set V)ᶜ)).Adj a b) : f a.val=f b.val := by
    by_contra hn; exact a.property (cross _ _ h hn).1
  obtain ⟨walk⟩ := p
  have same {a b : ((B:Set V)ᶜ : Set V)} (w : (G.induce ((B:Set V)ᶜ)).Walk a b) : f a.val=f b.val := by
    induction w with
    | nil => rfl
    | cons h _ ih => exact (inside _ _ h).trans ih
  have l : f u=f x := by by_contra hn; exact hx (cross _ _ hux hn).2
  have r : f v=f y := by by_contra hn; exact hy (cross _ _ hvy hn).2
  exact (fixed u hu).symm.trans (l.trans ((same walk).trans (r.symm.trans (fixed v hv))))
end CutWingCore1491

namespace CutWingCore1491
open CutSeparator1491
open CycleCut1491
variable {V : Type} [Fintype V] [DecidableEq V]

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

theorem fiber_cut_iff (G : SimpleGraph V) (hg : G.Connected) (B : Finset V) (hB : Nonseparable G B)
    (label : V → V) (fixed : ∀ v∈B,label v=v)
    (cross : ∀ x y,G.Adj x y → label x≠label y → x∈B ∧ y∈B)
    (u : V) (hu : u∈B) : u∈cuts G ↔ ∃ x, x≠u ∧ label x=u := by
  classical
  obtain ⟨t,ht,htu⟩ := B.exists_mem_ne hB.1 u
  constructor
  · intro hcut
    by_contra! no
    apply (mem_cuts G u).1 hcut
    apply delete_if_neighbors_together G hg u t htu
    intro y ha
    have hyB : y∈B := (cross y u ha (by rw [fixed _ hu]; exact no y ha.ne)).1
    have sub : (↑(B.erase u):Set V) ⊆ ({u}ᶜ:Set V) := fun x hx => (Finset.mem_erase.mp hx).1
    let f := G.induceHomOfLE sub
    exact ((hB.2.2 u hu) ⟨t,Finset.mem_erase.mpr ⟨htu,ht⟩⟩ ⟨y,Finset.mem_erase.mpr ⟨ha.ne,hyB⟩⟩).map f.toHom
  · rintro ⟨x,hxu,hx⟩
    apply (mem_cuts G u).2
    intro hc
    let D := G.induce ({u}ᶜ:Set V)
    have stays {a b : ({u}ᶜ:Set V)} (w : D.Walk a b) (h : label a.val=u) : label b.val=u := by
      induction w with
      | nil => exact h
      | @cons a b c ha p ih =>
        apply ih
        by_contra hb
        have left := (cross a.val b.val ha (fun e => hb (e ▸ h))).1
        exact a.property ((fixed _ left).symm.trans h)
    obtain ⟨w⟩ := hc (⟨x,hxu⟩ : ({u}ᶜ:Set V)) ⟨t,htu⟩
    exact htu ((fixed t ht).symm.trans (stays w hx))

theorem maximal_core_structure (G : SimpleGraph V) (hg : G.Connected) (B : Finset V)
    (hB : Nonseparable G B) (hmax : ∀ D : Finset V, B⊆D → Nonseparable G D → D=B) :
    ∃ label : V → V, (∀ x, label x∈B) ∧ (∀ u∈B,label u=u) ∧
      (∀ u∈B,(G.induce {x | label x=u}).Connected) ∧
      (∀ x y, G.Adj x y → label x≠label y → x∈B ∧ y∈B) ∧
      (∀ u∈B, u∈cuts G ↔ ∃ x, x≠u ∧ label x=u) := by
  obtain ⟨f,hm,hf,hc,hx⟩ := maximal_connected_fibers G hg B hB hmax
  exact ⟨f,hm,hf,hc,hx,fiber_cut_iff G hg B hB f hf hx⟩
end CutWingCore1491
end

section
namespace CutWingCore1491
open CutSeparator1491
open CycleCut1491
variable {V : Type} [Fintype V] [DecidableEq V]
def MaxBlock (G : SimpleGraph V) (B : Finset V) : Prop :=
  Nonseparable G B ∧ ∀ D : Finset V, B⊆D → Nonseparable G D → D=B
def Heavy (G : SimpleGraph V) (B : Finset V) : Prop := MaxBlock G B ∧ 3 ≤ (B ∩ cuts G).card

theorem extend_maximal (G : SimpleGraph V) (S : Finset V) (hS : Nonseparable G S) :
    ∃ B : Finset V, S⊆B ∧ MaxBlock G B := by
  classical
  let family := Finset.univ.filter (fun T : Finset V => S⊆T ∧ Nonseparable G T)
  have mem (T : Finset V) : T∈family ↔ S⊆T ∧ Nonseparable G T := by simp [family]
  obtain ⟨B,hB,hbest⟩ := Finset.exists_max_image family Finset.card ⟨S,(mem S).2 ⟨Finset.Subset.rfl,hS⟩⟩
  obtain ⟨hs,hh⟩ := (mem B).1 hB
  refine ⟨B,hs,hh,fun D hd hD => ?_⟩
  exact (Finset.eq_of_subset_of_card_le hd (hbest D ((mem D).2 ⟨hs.trans hd,hD⟩))).symm

theorem monochrome (G : SimpleGraph V) (B C : Finset V) (hC : Nonseparable G C)
    (f : V → V) (hm : ∀ v,f v∈B) (hf : ∀ u∈B,f u=u)
    (cross : ∀ x y, G.Adj x y → f x≠f y → x∈B ∧ y∈B)
    (x : V) (hx : x∈C) (hout : x∉B) : ∀ y∈C,f y=f x := by
  classical
  let u := f x
  have hu : u∈B := hm x
  have hxu : x≠u := fun h => hout (h ▸ hu)
  have hc : (G.induce (↑(C.erase u):Set V)).Connected := by
    by_cases h : u∈C
    · exact hC.2.2 u h
    · rw [Finset.erase_eq_of_notMem h]; exact hC.2.1
  have stays {a b : (↑(C.erase u):Set V)} (p : (G.induce (↑(C.erase u):Set V)).Walk a b)
      (h : f a.val=u) : f b.val=u := by
    induction p with
    | nil => exact h
    | @cons a b c ha w ih =>
      apply ih
      by_contra hn
      have hb := (cross _ _ ha (fun e => hn (e ▸ h))).1
      exact (Finset.mem_erase.mp a.property).1 ((hf _ hb).symm.trans h)
  intro y hy
  by_cases he : y=u
  · rw [he]; exact hf _ hu
  · obtain ⟨p⟩ := hc ⟨x,Finset.mem_erase.mpr ⟨hxu,hx⟩⟩ ⟨y,Finset.mem_erase.mpr ⟨he,hy⟩⟩
    exact stays p rfl

theorem hit_port (G : SimpleGraph V) (B : Finset V) (f : V → V) (hf : ∀ u∈B,f u=u)
    (cross : ∀ x y,G.Adj x y → f x≠f y → x∈B ∧ y∈B)
    {x y : V} (p : G.Walk x y) (h : f x≠f y) : f x∈p.support := by
  induction p with
  | nil => exact (h rfl).elim
  | @cons a b c ab p ih =>
    by_cases he : f a=f b
    · exact List.mem_cons_of_mem _ (he ▸ ih (fun e => h (he.trans e)))
    · have hh := hf _ (cross _ _ ab he).1
      rw [hh]; exact List.mem_cons_self ..

theorem farther (G : SimpleGraph V) (hg : G.Connected) (B : Finset V) (f : V → V)
    (hm : ∀ v,f v∈B) (hf : ∀ u∈B,f u=u)
    (cross : ∀ x y,G.Adj x y → f x≠f y → x∈B ∧ y∈B)
    (s y : V) (hy : f s≠f y) : G.dist s (f s) < G.dist s y := by
  classical
  obtain ⟨p,hp⟩ := hg.exists_walk_length_eq_dist s y
  have hit := hit_port G B f hf cross p hy
  have ne : f s≠y := fun h => hy ((hf _ (hm s)).symm.trans (congrArg f h))
  have lt := p.length_takeUntil_lt_length hit ne
  exact (G.dist_le (p.takeUntil (f s) hit)).trans_lt (lt.trans_eq hp)

noncomputable def closest (G : SimpleGraph V) (s : V) (B : Finset V) (h : B.Nonempty) : V :=
  Classical.choose (Finset.exists_min_image B (G.dist s) h)
theorem closest_spec (G : SimpleGraph V) (s : V) (B : Finset V) (h : B.Nonempty) :
    closest G s B h∈B ∧ ∀y∈B,G.dist s (closest G s B h) ≤ G.dist s y :=
  Classical.choose_spec (Finset.exists_min_image B (G.dist s) h)
noncomputable def depth (G : SimpleGraph V) (s : V) (B : Finset V) : ℕ :=
  if h:B.Nonempty then G.dist s (closest G s B h) else 0

end CutWingCore1491
end

section
namespace CutJunction1491
open CutFlower1491
open CycleCut1491 CoreCut1491
theorem rehang_cuts {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x y : V) (r : W)
    (hH : H.Connected) (hK : K.Connected) (hw : ∃w:W,w≠r)
    (hx : x∈cuts H) (hy : y∈cuts H)
    (hlt : connected_vertex_subset_count_through H y < connected_vertex_subset_count_through H x) :
    (graph_glue_at_root H K y r).Connected ∧
    cut_vertex_count (graph_glue_at_root H K y r) = cut_vertex_count (graph_glue_at_root H K x r) ∧
    connected_vertex_subset_count (graph_glue_at_root H K y r) < connected_vertex_subset_count (graph_glue_at_root H K x r) := by
  have hxy : x≠y := fun e => (e ▸ hlt).false
  have hx' := glue_cut_formula H K x r hH hK ⟨y,hxy.symm⟩ hw
  have hy' := glue_cut_formula H K y r hH hK ⟨x,hxy⟩ hw
  rw [Finset.card_erase_of_mem hx] at hx'
  rw [Finset.card_erase_of_mem hy] at hy'
  obtain ⟨w,hw⟩ := hw
  have hs := pair_strict K r w hw.symm
  have hp := connected_vertex_subset_count_through_two_pos K r w hK
  have hwgt : 0 < (connected_vertex_subset_count_through K r : ℤ)-1 := by omega
  have hd : 0 < (connected_vertex_subset_count_through H x:ℤ) - (connected_vertex_subset_count_through H y:ℤ) := by omega
  have hm := mul_pos hwgt hd
  have he := graph_root_rehang_connected_set_difference H K x y r
  exact ⟨join_conn _ _ _ _ hH hK,hy'.trans hx'.symm,by omega⟩

theorem middle_move {A B C D E : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E]
    (L : SimpleGraph A) (P : SimpleGraph B) (Q : SimpleGraph C) (R : SimpleGraph D) (K : SimpleGraph E)
    (a : A) (u v : B) (s t : C) (b : D) (r : E)
    (ha : ∃z:A,z≠a) (hb : ∃z:D,z≠b) (hr : ∃z:E,z≠r)
    (hn : v≠u) (hm : t≠s) (hL : L.Connected) (hP : P.Connected) (hQ : Q.Connected)
    (hR : R.Connected) (hK : K.Connected)
    (hpre : connected_vertex_subset_count_through P u=connected_vertex_subset_count_through P v)
    (hsuf : connected_vertex_subset_count_through Q s=connected_vertex_subset_count_through Q t) :
    let T := graph_glue_at_root L P a u
    let tv : A ⊕ {z : B // z≠u} := Sum.inr ⟨v,hn⟩
    let U := graph_glue_at_root T Q tv s
    let ut : (A ⊕ {z : B // z≠u}) ⊕ {z : C // z≠s} := Sum.inr ⟨t,hm⟩
    let G := graph_glue_at_root U R ut b
    let x := Sum.inl (Sum.inl (Sum.inl a))
    let y := Sum.inl (Sum.inl tv)
    let z := Sum.inl ut
    ∃ w, (w=x ∨ w=z) ∧ (graph_glue_at_root G K w r).Connected ∧
      cut_vertex_count (graph_glue_at_root G K w r)=cut_vertex_count (graph_glue_at_root G K y r) ∧
      connected_vertex_subset_count (graph_glue_at_root G K w r) < connected_vertex_subset_count (graph_glue_at_root G K y r) := by
  let T := graph_glue_at_root L P a u
  let tv : A ⊕ {z : B // z≠u} := Sum.inr ⟨v,hn⟩
  let U := graph_glue_at_root T Q tv s
  let ut : (A ⊕ {z : B // z≠u}) ⊕ {z : C // z≠s} := Sum.inr ⟨t,hm⟩
  let G := graph_glue_at_root U R ut b
  have hT := join_conn L P a u hL hP
  have hU := join_conn T Q tv s hT hQ
  have hG := join_conn U R ut b hU hR
  have hxT := glue_new_cut L P a u ha ⟨v,hn⟩
  have hxU := (left_cut T Q tv (Sum.inl a) s (by simp [tv]) hQ).2 hxT
  have hyU := glue_new_cut T Q tv s ⟨Sum.inl a,by simp [tv]⟩ ⟨t,hm⟩
  have hx := (left_cut U R ut (Sum.inl (Sum.inl a)) b (by simp [ut]) hR).2 hxU
  have hy := (left_cut U R ut (Sum.inl tv) b (by simp [ut]) hR).2 hyU
  have hz := glue_new_cut U R ut b ⟨Sum.inl tv,by simp [ut]⟩ hb
  have h := middle_graph L P Q R a u v s t b hn hm hP hQ hpre hsuf
  rcases h with h | h
  · exact ⟨_,Or.inl rfl,rehang_cuts G K _ _ r hG hK hr hy hx h⟩
  · exact ⟨_,Or.inr rfl,rehang_cuts G K _ _ r hG hK hr hy hz h⟩
end CutJunction1491
end

section
namespace CutTwoPort1491
open BlockGraft1491
variable {V X Y : Type} [DecidableEq V] [DecidableEq X] [DecidableEq Y]

structure Region (G : SimpleGraph V) (H : SimpleGraph X) (S : Set V) where
  incl : H ↪g G
  covers : ∀v,(∃w,incl w=v) ↔ v∈S

def induced (G : SimpleGraph V) (S : Set V) : Region G (G.induce S) S where
  incl := {toFun:=Subtype.val,inj':=Subtype.val_injective,map_rel_iff':=Iff.rfl}
  covers := fun _ => ⟨fun ⟨w,h⟩ => h ▸ w.property,fun h => ⟨⟨_,h⟩,rfl⟩⟩

noncomputable def regionIso {G : SimpleGraph V} {H : SimpleGraph X} {S : Set V} (R : Region G H S) :
    H ≃g G.induce S := by
  let f (x : X) : S := ⟨R.incl x,(R.covers _).1 ⟨x,rfl⟩⟩
  have sur : Function.Surjective f := by
    intro v; obtain ⟨w,hw⟩ := (R.covers _).2 v.property; exact ⟨w,Subtype.ext hw⟩
  exact
    { toEquiv := Equiv.ofBijective f ⟨fun _ _ h => R.incl.injective (congrArg Subtype.val h),sur⟩
      map_rel_iff' := R.incl.map_rel_iff }

noncomputable def unite {G : SimpleGraph V} {H : SimpleGraph X} {K : SimpleGraph Y} {S T : Set V}
    (P : Region G H S) (Q : Region G K T) (x : X) (r : Y) (hr : P.incl x=Q.incl r)
    (inter : ∀v∈S,v∈T → v=P.incl x)
    (sep : ∀v∈S,v≠P.incl x → ∀w∈T,w≠P.incl x → ¬G.Adj v w) :
    Region G (graph_glue_at_root H K x r) (S∪T) := by
  have meet (a b) (he : P.incl a=Q.incl b) : a=x ∧ b=r := by
    have h := inter _ ((P.covers _).1 ⟨a,rfl⟩) ((Q.covers _).1 ⟨b,he.symm⟩)
    exact ⟨P.incl.injective h,Q.incl.injective (he.symm.trans (h.trans hr))⟩
  have outside (a b) (ha : a≠x) (hb : b≠r) := sep _ ((P.covers _).1 ⟨a,rfl⟩) (fun h => ha (P.incl.injective h)) _
    ((Q.covers _).1 ⟨b,rfl⟩) (fun h => hb (Q.incl.injective (h.trans hr)))
  let E := glueEmb P.incl Q.incl x r hr meet outside
  refine ⟨E,fun v => ⟨?_,?_⟩⟩
  · rintro ⟨w,rfl⟩
    cases w with
    | inl a => exact Or.inl ((P.covers _).1 ⟨a,rfl⟩)
    | inr b => exact Or.inr ((Q.covers _).1 ⟨b.val,rfl⟩)
  · rintro (h|h)
    · obtain ⟨a,ha⟩ := (P.covers _).2 h; exact ⟨Sum.inl a,ha⟩
    · obtain ⟨b,hb⟩ := (Q.covers _).2 h
      by_cases he : b=r
      · exact ⟨Sum.inl x,hr.trans (he ▸ hb)⟩
      · exact ⟨Sum.inr ⟨b,he⟩,hb⟩
end CutTwoPort1491
end

section
namespace CutTwoPort1491
open CycleCut1491
variable {V : Type} [Fintype V] [DecidableEq V]

structure Wing (G : SimpleGraph V) (y : V) where
  block : Finset V
  far : V
  distinct : far≠y
  near_in : y∈block
  far_in : far∈block
  del : (G.induce (↑(block.erase y):Set V)).Connected
  f : V → V
  into : ∀v,f v∈block
  fixes : ∀v∈block,f v=v
  fibers : ∀u∈block,(G.induce {v | f v=u}).Connected
  cross : ∀a b,G.Adj a b → f a≠f b → a∈block ∧ b∈block
  ports : ∀v,v≠f v → f v=far ∨ f v=y

def wing {G : SimpleGraph V} {y : V} (P : Wing G y) : Set V := {v | v=y ∨ P.f v≠y}
def armFiber {G : SimpleGraph V} {y : V} (P : Wing G y) : Set V := {v | P.f v=P.far}

theorem wing_union {G : SimpleGraph V} {y : V} (P : Wing G y) :
    wing P=armFiber P ∪ (P.block:Set V) := by
  ext v
  constructor
  · rintro (rfl|h)
    · exact Or.inr P.near_in
    · by_cases hm : v∈P.block
      · exact Or.inr hm
      · exact Or.inl ((P.ports v (fun he => hm (he.symm ▸ P.into v))).resolve_right h)
  · rintro (h|h)
    · exact Or.inr (fun he => P.distinct ((show P.f v=P.far from h).symm.trans he))
    · by_cases eq : v=y
      · exact Or.inl eq
      · exact Or.inr (fun he => eq ((P.fixes v h).symm.trans he))

theorem wing_edge {G : SimpleGraph V} {y : V} (P : Wing G y) {a b : V} (ha : a≠y) (hb : b≠y)
    (adj : G.Adj a b) : a∈wing P ↔ b∈wing P := by
  have forward {a b} (ha : a≠y) (hb : b≠y) (h : G.Adj a b) (inside : a∈wing P) : b∈wing P := by
    have e := inside.resolve_left ha
    right
    intro he
    have hB := (P.cross a b h (fun h' => e (h'.trans he))).2
    exact hb ((P.fixes _ hB).symm.trans he)
  exact ⟨forward ha hb adj,forward hb ha adj.symm⟩

theorem wing_minus_connected {G : SimpleGraph V} {y : V} (P : Wing G y) :
    (G.induce {v | v∈wing P ∧ v≠y}).Connected := by
  have eq : {v | v∈wing P ∧ v≠y}=armFiber P ∪ (↑(P.block.erase y):Set V) := by
    ext v
    rw [Set.mem_setOf_eq,wing_union]
    constructor
    · rintro ⟨h,ne⟩; rcases h with h|h; exact Or.inl h; exact Or.inr (Finset.mem_erase.mpr ⟨ne,h⟩)
    · rintro (hf|hB)
      · refine ⟨Or.inl hf,?_⟩; intro he; subst v
        exact P.distinct ((show P.f y=P.far from hf).symm.trans (P.fixes _ P.near_in))
      · exact ⟨Or.inr (Finset.mem_erase.mp hB).2,(Finset.mem_erase.mp hB).1⟩
  rw [eq]
  exact SimpleGraph.induce_union_connected (P.fibers _ P.far_in).preconnected P.del.preconnected
    ⟨P.far,P.fixes _ P.far_in,Finset.mem_erase.mpr ⟨P.distinct,P.far_in⟩⟩

noncomputable def limb {G : SimpleGraph V} {y : V} (P : Wing G y) :
    Region G (graph_glue_at_root (G.induce (armFiber P)) (G.induce (P.block:Set V))
      ⟨P.far,P.fixes _ P.far_in⟩ ⟨P.far,P.far_in⟩) (armFiber P ∪ (P.block:Set V)) := by
  apply unite (induced G (armFiber P)) (induced G (P.block:Set V)) _ _ rfl
  · intro v ha hb; exact (P.fixes _ hb).symm.trans ha
  · intro a ha hane b hb hbne adj
    have ne : P.f a≠P.f b := fun he => hbne ((P.fixes _ hb).symm.trans (he.symm.trans ha))
    exact hane ((P.fixes _ (P.cross _ _ adj ne).1).symm.trans ha)

theorem wing_disjoint {G : SimpleGraph V} {y : V} (P Q : Wing G y) (opposite : Q.f P.far=y) :
    ∀v∈wing P,v∈wing Q → v=y := by
  intro v hv hq
  by_contra hn
  let S := {w | w∈wing P ∧ w≠y}
  have start : P.far∈S := ⟨Or.inr (fun he => P.distinct ((P.fixes _ P.far_in).symm.trans he)),P.distinct⟩
  have along {a b : S} (p : (G.induce S).Walk a b) : a.val∈wing Q ↔ b.val∈wing Q := by
    induction p with
    | nil => rfl
    | @cons a b c h _ ih => exact (wing_edge Q a.property.2 b.property.2 h).trans ih
  obtain ⟨p⟩ := wing_minus_connected P (⟨P.far,start⟩ : S) ⟨v,hv,hn⟩
  exact ((along p).2 hq).elim P.distinct (fun ne => ne opposite)
end CutTwoPort1491
end

section
namespace CutTwoPort1491
open BlockGraft1491
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {y : V}

abbrev farB (P : Wing G y) : (P.block : Set V) := ⟨P.far,P.far_in⟩
abbrev nearB (P : Wing G y) : (P.block : Set V) := ⟨y,P.near_in⟩
abbrev farF (P : Wing G y) : armFiber P := ⟨P.far,P.fixes _ P.far_in⟩
abbrev Tgraph (P : Wing G y) := graph_glue_at_root (G.induce (armFiber P)) (G.induce (P.block:Set V)) (farF P) (farB P)
abbrev joinP (P : Wing G y) : (armFiber P) ⊕ {z : (P.block:Set V) // z≠farB P} :=
  Sum.inr ⟨nearB P,fun h => P.distinct (congrArg Subtype.val h).symm⟩
abbrev Ugraph (P Q : Wing G y) := graph_glue_at_root (Tgraph P) (G.induce (Q.block:Set V)) (joinP P) (nearB Q)
abbrev farQ (P Q : Wing G y) : ((armFiber P) ⊕ {z : (P.block:Set V) // z≠farB P}) ⊕ {z : (Q.block:Set V) // z≠nearB Q} :=
  Sum.inr ⟨farB Q,fun h => Q.distinct (congrArg Subtype.val h)⟩
abbrev pairGraph (P Q : Wing G y) := graph_glue_at_root (Ugraph P Q) (G.induce (armFiber Q)) (farQ P Q) (farF Q)
def remainder (P Q : Wing G y) : Set V := {a | a=y ∨ (a∉wing P ∧ a∉wing Q)}
abbrev model (P Q : Wing G y) := graph_glue_at_root (pairGraph P Q) (G.induce (remainder P Q))
  (Sum.inl (Sum.inl (joinP P))) (⟨y,Or.inl rfl⟩ : remainder P Q)

theorem remainder_connected (P Q : Wing G y) (hg : G.Connected) :
    (G.induce (remainder P Q)).Connected := by
  let S := remainder P Q
  let r : S := ⟨y,Or.inl rfl⟩
  have reach {a b} (p : G.Walk a b) (ha : a∈S) (hb : b=y) : (G.induce S).Reachable ⟨a,ha⟩ r := by
    induction p with
    | nil => exact (show (⟨_,ha⟩ : S)=r from Subtype.ext hb) ▸ .refl _
    | @cons a b c h _ ih =>
      by_cases eq : a=y
      · have he : (⟨a,ha⟩ : S)=r := Subtype.ext eq
        rw [he]
      · have hS : b∈S := by
          by_cases eb : b=y
          · exact Or.inl eb
          · have out := ha.resolve_left eq
            exact Or.inr ⟨fun hh => out.1 ((wing_edge P eq eb h).2 hh),fun hh => out.2 ((wing_edge Q eq eb h).2 hh)⟩
        exact (SimpleGraph.Adj.reachable (show (G.induce S).Adj ⟨a,ha⟩ ⟨b,hS⟩ from h)).trans (ih hS hb)
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨r,fun v => ?_⟩
  obtain ⟨p⟩ := hg v.val y; exact (reach p v.property rfl).symm

theorem three_shores (P Q : Wing G y) (hg : G.Connected) (opposite : Q.f P.far=y) :
    (G.induce (remainder P Q)).Connected ∧ Nonempty (model P Q ≃g G) := by
  classical
  let S := armFiber P ∪ (P.block:Set V)
  let Z := S ∪ (Q.block:Set V)
  let J := Z ∪ armFiber Q
  have ps : S=wing P := (wing_union P).symm
  have qb {a : V} (h : a∈Q.block) : a∈wing Q := wing_union Q ▸ Or.inr h
  have qf {a : V} (h : a∈armFiber Q) : a∈wing Q := wing_union Q ▸ Or.inl h
  have sep := wing_disjoint P Q opposite
  have cross {a b : V} (ha : a∈wing P) (na : a≠y) (hb : b∈wing Q) (nb : b≠y) :
      ¬G.Adj a b := fun h => nb (sep _ ((wing_edge P na nb h).1 ha) hb)
  let L := limb P
  have ly : L.incl (joinP P)=y := rfl
  let U : Region G (Ugraph P Q) Z := unite L (induced G (Q.block:Set V)) (joinP P) (nearB Q) ly
    (fun a ha hb => sep a (ps ▸ ha) (qb hb)) (fun _ ha na _ hb nb => cross (ps ▸ ha) na (qb hb) nb)
  have uz : U.incl (farQ P Q)=Q.far := rfl
  have mf {a : V} (ha : a∈armFiber Q) : a≠y := fun he => Q.distinct ((show Q.f a=Q.far from ha).symm.trans
    ((congrArg Q.f he).trans (Q.fixes y Q.near_in)))
  have inter (a : V) (ha : a∈Z) (hb : a∈armFiber Q) : a=Q.far := by
    rcases ha with ha|ha
    · exact (mf hb (sep _ (ps ▸ ha) (qf hb))).elim
    · exact (Q.fixes a ha).symm.trans hb
  have noedge (a : V) (ha : a∈Z) (na : a≠Q.far) (b : V) (hb : b∈armFiber Q) (nb : b≠Q.far) :
      ¬G.Adj a b := by
    have base (h : a∈Q.block) (adj : G.Adj a b) : False := by
      have ne : Q.f a≠Q.f b := fun eql => na ((Q.fixes _ h).symm.trans (eql.trans hb))
      exact nb ((Q.fixes _ (Q.cross _ _ adj ne).2).symm.trans hb)
    rcases ha with ha|ha
    · by_cases eq : a=y
      · exact base (eq ▸ Q.near_in)
      · exact cross (ps ▸ ha) eq (qf hb) (mf hb)
    · exact base ha
  let W : Region G (pairGraph P Q) J := unite U (induced G (armFiber Q)) (farQ P Q) (farF Q) uz inter noedge
  have jiff (a : V) : a∈J ↔ a∈wing P ∨ a∈wing Q := by
    simp only [J,Z,Set.mem_union,ps,wing_union Q,SetLike.mem_coe]; tauto
  have wy : W.incl (Sum.inl (Sum.inl (joinP P)))=y := rfl
  have sep' (a : V) (ha : a∈J) (ha' : a∈remainder P Q) : a=y := by
    rcases ha' with eq|out; exact eq
    exact ((jiff _).1 ha).elim (fun h => (out.1 h).elim) (fun h => (out.2 h).elim)
  have edge' (a : V) (ha : a∈J) (na : a≠y) (b : V) (hb : b∈remainder P Q) (nb : b≠y) (h : G.Adj a b) : False := by
    have out := hb.resolve_left nb
    exact ((jiff _).1 ha).elim (fun hh => out.1 ((wing_edge P na nb h).1 hh)) (fun hh => out.2 ((wing_edge Q na nb h).1 hh))
  let K : Region G (model P Q) (J∪remainder P Q) := unite W (induced G (remainder P Q)) _ _ wy sep' edge'
  have sur : Function.Surjective K.incl := by
    intro a; apply (K.covers _).2; by_cases ha : a∈J; exact Or.inl ha
    exact Or.inr (Or.inr ⟨fun hh => ha ((jiff _).2 (Or.inl hh)),fun hh => ha ((jiff _).2 (Or.inr hh))⟩)
  exact ⟨remainder_connected P Q hg,⟨RelIso.ofSurjective K.incl sur⟩⟩
end CutTwoPort1491
end

section
namespace CutTwoPort1491
open CycleCut1491 CutWingCore1491
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem other_mono (B C : Finset V) (hB : MaxBlock G B) (hC : MaxBlock G C) (ne : C≠B)
    (f : V → V) (hm : ∀v,f v∈B) (hf : ∀v∈B,f v=v)
    (cross : ∀x y,G.Adj x y → f x≠f y → x∈B ∧ y∈B) (y : V) (hy : y∈B) (hy' : y∈C) :
    ∀x∈C,f x=y := by
  obtain ⟨z,hz,ho⟩ : ∃z∈C,z∉B := by by_contra! sub; exact ne (hC.2 _ sub hB.1).symm
  have same := monochrome G B C hC.1 f hm hf cross z hz ho
  exact fun x hx => (same x hx).trans ((same y hy').symm.trans (hf y hy))

theorem shared_cut (hg : G.Connected) (B C : Finset V) (hB : MaxBlock G B) (hC : MaxBlock G C)
    (ne : C≠B) (y : V) (hy : y∈B) (hy' : y∈C) : y∈cuts G := by
  obtain ⟨f,hm,hf,_,cross,cut⟩ := maximal_core_structure G hg B hB.1 hB.2
  obtain ⟨w,hw,hne⟩ := C.exists_mem_ne hC.1.1 y
  exact (cut y hy).2 ⟨w,hne,other_mono B C hB hC ne f hm hf cross y hy hy' w hw⟩

theorem make_wing (hg : G.Connected) (B : Finset V) (hB : MaxBlock G B) (y : V) (hy : y∈B) (hyc : y∈cuts G)
    (hc : (B ∩ cuts G).card=2) :
    ∃P : Wing G y,P.block=B ∧ P.far∈cuts G ∧ ∃z : armFiber P,z≠farF P := by
  classical
  obtain ⟨f,hm,hf,hconn,hcross,hcut⟩ := maximal_core_structure G hg B hB.1 hB.2
  obtain ⟨x,hx,ne⟩ := (B ∩ cuts G).exists_mem_ne (by omega) y
  have hxB := (Finset.mem_inter.mp hx).1
  have hxC := (Finset.mem_inter.mp hx).2
  have pair : {x,y}=B ∩ cuts G := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha; simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl; exact hx; exact Finset.mem_inter.mpr ⟨hy,hyc⟩
    · simp [hc,ne]
  have ports (v) (h : v≠f v) : f v=x ∨ f v=y := by
    have hh : f v∈B ∩ cuts G := Finset.mem_inter.mpr ⟨hm v,(hcut _ (hm v)).2 ⟨v,h,rfl⟩⟩
    simpa only [←pair,Finset.mem_insert,Finset.mem_singleton] using hh
  let P : Wing G y := ⟨B,x,ne,hy,hxB,hB.1.2.2 y hy,f,hm,hf,hconn,hcross,ports⟩
  obtain ⟨z,hz,eq⟩ := (hcut x hxB).1 hxC
  exact ⟨P,rfl,hxC,⟨z,eq⟩,fun he => hz (congrArg Subtype.val he)⟩
end CutTwoPort1491
end

section
namespace CutTwoPort1491
open CycleCut1491 CycleCut1491.Word CutWingCore1491
theorem no_middle {n : ℕ} (G : SimpleGraph (Fin n)) (hg : G.Connected)
    (minimal : ∀H : SimpleGraph (Fin n),H.Connected → cut_vertex_count H=cut_vertex_count G →
      connected_vertex_subset_count G ≤ connected_vertex_subset_count H)
    (y : Fin n) (B C : Finset (Fin n)) (hB : MaxBlock G B) (hC : MaxBlock G C) (hne : B≠C)
    (hy : y∈B) (hy' : y∈C) (bc : (B ∩ cuts G).card=2) (cc : (C ∩ cuts G).card=2)
    (symB : ∀u v : (B:Set (Fin n)),u.val∈cuts G → v.val∈cuts G →
      connected_vertex_subset_count_through (G.induce (B:Set (Fin n))) u =
      connected_vertex_subset_count_through (G.induce (B:Set (Fin n))) v)
    (symC : ∀u v : (C:Set (Fin n)),u.val∈cuts G → v.val∈cuts G →
      connected_vertex_subset_count_through (G.induce (C:Set (Fin n))) u =
      connected_vertex_subset_count_through (G.induce (C:Set (Fin n))) v) :
    ∀D : Finset (Fin n), MaxBlock G D → y∈D → D=B ∨ D=C := by
  classical
  intro D hD yd
  by_contra! neq
  have yc := shared_cut hg B C hB hC hne.symm y hy hy'
  obtain ⟨P,hPB,pCut,hL⟩ := make_wing hg B hB y hy yc bc
  obtain ⟨Q,hQC,qCut,hR⟩ := make_wing hg C hC y hy' yc cc
  subst B; subst C
  have onP := other_mono Q.block P.block hC hB hne Q.f Q.into Q.fixes Q.cross y hy' hy
  obtain ⟨hK,⟨iso⟩⟩ := three_shores P Q hg (onP P.far P.far_in)
  obtain ⟨z,hz,zne⟩ := D.exists_mem_ne hD.1.1 y
  have ext (W : Wing G y) (hW : MaxBlock G W.block) (neq : D≠W.block) : z∉wing W := by
    have eq := other_mono W.block D hW hD neq W.f W.into W.fixes W.cross y W.near_in yd z hz
    exact fun h => h.elim zne (fun hn => hn eq)
  let r : remainder P Q := ⟨y,Or.inl rfl⟩
  have more : ∃v : remainder P Q,v≠r := ⟨⟨z,Or.inr ⟨ext P hB neq.1,ext Q hC neq.2⟩⟩,fun he => zne (congrArg Subtype.val he)⟩
  have hm := CutJunction1491.middle_move (G.induce (armFiber P)) (G.induce (P.block:Set (Fin n)))
    (G.induce (Q.block:Set (Fin n))) (G.induce (armFiber Q)) (G.induce (remainder P Q))
    (farF P) (farB P) (nearB P) (nearB Q) (farB Q) (farF Q) r hL hR more
    (fun h => P.distinct (congrArg Subtype.val h).symm) (fun h => Q.distinct (congrArg Subtype.val h))
    (P.fibers _ P.far_in) hB.1.2.1 hC.1.2.1 (Q.fibers _ Q.far_in) hK
    (symB _ _ pCut yc) (symC _ _ yc qCut)
  obtain ⟨w,_,hconn,hcut,hcount⟩ := hm
  let T : RootedGraph := {V:=_,graph:=model P Q,root:=Sum.inl (Sum.inl (Sum.inl (joinP P)))}
  let A : RootedGraph := {V:=_,graph:=graph_glue_at_root (pairGraph P Q) (G.induce (remainder P Q)) w r,root:=Sum.inl w}
  obtain ⟨H,hH,hc,hN⟩ := CutFlower1491.transfer_competitor G T A iso.symm hconn rfl hcut hcount
  exact (Nat.not_lt_of_ge (minimal H hH hc)) hN
theorem root_iso {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (e : G ≃g H) (u : V) :
    connected_vertex_subset_count_through G u=connected_vertex_subset_count_through H (e u) := by
  classical
  unfold connected_vertex_subset_count_through
  apply Finset.card_bijective e.toEquiv.finsetCongr e.toEquiv.finsetCongr.bijective
  intro S
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Equiv.finsetCongr_apply]
  exact and_congr (Finset.mem_map' e.toEquiv.toEmbedding).symm (graph_iso_induced_connected_iff G H e S)

theorem cycles_no_middle {n : ℕ} (G : SimpleGraph (Fin n)) (hg : G.Connected)
    (minimal : ∀H : SimpleGraph (Fin n),H.Connected → cut_vertex_count H=cut_vertex_count G →
      connected_vertex_subset_count G ≤ connected_vertex_subset_count H)
    (y : Fin n) (B C : Finset (Fin n)) (hB : MaxBlock G B) (hC : MaxBlock G C) (hne : B≠C)
    (hy : y∈B) (hy' : y∈C) (bc : (B ∩ cuts G).card=2) (cc : (C ∩ cuts G).card=2)
    (modelB : Nonempty (G.induce (B:Set (Fin n)) ≃g SimpleGraph.cycleGraph B.card))
    (modelC : Nonempty (G.induce (C:Set (Fin n)) ≃g SimpleGraph.cycleGraph C.card)) :
    ∀D : Finset (Fin n), MaxBlock G D → y∈D → D=B ∨ D=C := by
  have equal (S : Finset (Fin n)) (hs : 2 ≤ S.card)
      (e : G.induce (S:Set (Fin n)) ≃g SimpleGraph.cycleGraph S.card) (a b : (S:Set (Fin n))) :
      connected_vertex_subset_count_through (G.induce (S:Set (Fin n))) a =
      connected_vertex_subset_count_through (G.induce (S:Set (Fin n))) b := by
    rw [root_iso _ _ e a,root_iso _ _ e b,cycle_graph_rooted_connected_vertex_subset_count _ hs,
      cycle_graph_rooted_connected_vertex_subset_count _ hs]
  obtain ⟨e⟩ := modelB
  obtain ⟨e'⟩ := modelC
  exact no_middle G hg minimal y B C hB hC hne hy hy' bc cc
    (fun a b _ _ => equal B hB.1.1 e a b) (fun a b _ _ => equal C hC.1.1 e' a b)
end CutTwoPort1491
end

theorem cut_minimizer_two_cyclic_two_port_blocks_exclude_any_third_block {n : ℕ} (G : SimpleGraph (Fin n)) (hg : G.Connected)
    (minimal : ∀H : SimpleGraph (Fin n),H.Connected → cut_vertex_count H=cut_vertex_count G →
      connected_vertex_subset_count G ≤ connected_vertex_subset_count H)
    (y : Fin n) (B C : Finset (Fin n)) (hB : CutWingCore1491.MaxBlock G B) (hC : CutWingCore1491.MaxBlock G C) (hne : B≠C)
    (hy : y∈B) (hy' : y∈C) (bc : (B ∩ CycleCut1491.cuts G).card=2) (cc : (C ∩ CycleCut1491.cuts G).card=2)
    (modelB : Nonempty (G.induce (B:Set (Fin n)) ≃g SimpleGraph.cycleGraph B.card))
    (modelC : Nonempty (G.induce (C:Set (Fin n)) ≃g SimpleGraph.cycleGraph C.card)) :
    ∀D : Finset (Fin n), CutWingCore1491.MaxBlock G D → y∈D → D=B ∨ D=C := by exact CutTwoPort1491.cycles_no_middle G hg minimal y B C hB hC hne hy hy' bc cc modelB modelC

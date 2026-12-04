import AFTD.Prelude
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.GraphGlueRootedSetConnectedIff
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.GraphGlueRightVertex
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Support

/-!
# cut_branching_block_has_simple_outer_branches_for_any_anchor

Topic: graphs   Node: 95d97899d9cb

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

Given any anchor in a connected graph containing a nonseparable subgraph with three global cut vertices, there is a maximal branching block with connected rooted fibers whose every outward block has at most two global cut vertices. The core cuts are precisely the nontrivial fibers.
-/

section
namespace CutPeripheral1491
open CycleCut1491 CycleCut1491.Word
variable {V : Type} [Fintype V] [DecidableEq V]

theorem shores (G : SimpleGraph V) (r : V) (ho : ∃ x : V, x≠r)
    (hcut : ¬(G.induce ({r}ᶜ : Set V)).Connected) :
    ∃ S : Finset V, r ∉ S ∧ S.Nonempty ∧ (∃ y, y≠r ∧ y ∉ S) ∧
      ∀ x ∈ S, ∀ y, y≠r → y ∉ S → ¬ G.Adj x y := by
  classical
  obtain ⟨a,ha⟩ := ho
  let D := G.induce ({r}ᶜ : Set V)
  let ai : ({r}ᶜ : Set V) := ⟨a,ha⟩
  obtain ⟨b,hb⟩ : ∃ b, ¬D.Reachable ai b := by
    by_contra! h
    exact hcut ((SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨ai,h⟩)
  let side (x : V) : Prop := ∃ h : x≠r, D.Reachable ai ⟨x,h⟩
  let S := Finset.univ.filter side
  have mem (x : V) : x∈S ↔ side x := by simp [S]
  refine ⟨S,fun h => ?_,⟨a,(mem a).2 ⟨ha,.refl _⟩⟩,⟨b.val,b.property,?_⟩,?_⟩
  · obtain ⟨hr,_⟩ := (mem r).1 h; exact hr rfl
  · intro h; obtain ⟨_,hw⟩ := (mem b.val).1 h; exact hb hw
  · intro x hx y hy hys hxy
    obtain ⟨hx',hr⟩ := (mem x).1 hx
    have hstep : D.Adj (⟨x,hx'⟩ : ({r}ᶜ : Set V)) ⟨y,hy⟩ := hxy
    exact hys ((mem y).2 ⟨hy,hr.trans hstep.reachable⟩)

noncomputable abbrev L (S : Finset V) (r : V) := {x : V // x=r ∨ x∈S}
noncomputable abbrev R (S : Finset V) := {x : V // x∉S}
noncomputable def legr (G : SimpleGraph V) (S : Finset V) (r : V) : RootedGraph where
  V := L S r
  graph := G.induce {x | x=r ∨ x∈S}
  root := ⟨r,Or.inl rfl⟩
noncomputable def regr (G : SimpleGraph V) (S : Finset V) (r : V) (hr : r∉S) : RootedGraph where
  V := R S
  graph := G.induce {x | x∉S}
  root := ⟨r,hr⟩

def scatter {S : Finset V} {r : V} (hr : r∉S) :
    L S r ⊕ {x : R S // x≠⟨r,hr⟩} → V
  | .inl x => x.val
  | .inr x => x.val.val

theorem scatter_bij {S : Finset V} {r : V} (hr : r∉S) : Function.Bijective (scatter hr) := by
  constructor
  · rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · change x.val=y.val.val at h
      rcases x.property with hx|hx
      · exact (y.property (Subtype.ext (h.symm.trans hx))).elim
      · exact (y.val.property (h ▸ hx)).elim
    · change x.val.val=y.val at h
      rcases y.property with hy|hy
      · exact (x.property (Subtype.ext (h.trans hy))).elim
      · exact (x.val.property (h.symm ▸ hy)).elim
    · exact congrArg Sum.inr (Subtype.ext (Subtype.ext h))
  · intro x
    by_cases hx : x=r ∨ x∈S
    · exact ⟨Sum.inl ⟨x,hx⟩,rfl⟩
    · exact ⟨Sum.inr ⟨⟨x,fun h => hx (Or.inr h)⟩,fun h => hx (Or.inl (congrArg Subtype.val h))⟩,rfl⟩

theorem glue_iso (G : SimpleGraph V) (S : Finset V) (r : V) (hr : r∉S)
    (sep : ∀ x ∈ S, ∀ y, y≠r → y∉S → ¬ G.Adj x y) :
    Nonempty (graph_glue_at_root (legr G S r).graph (regr G S r hr).graph
      (legr G S r).root (regr G S r hr).root ≃g G) := by
  classical
  let H := legr G S r
  let K := regr G S r hr
  let J := graph_glue_at_root H.graph K.graph H.root K.root
  have sameL (x y : L S r) : J.Adj (.inl x) (.inl y) ↔ G.Adj x.val y.val := by
    change (Sum.inl x ≠ (Sum.inl y : L S r ⊕ {w : R S // w≠⟨r,hr⟩}) ∧ (G.Adj x.val y.val ∨ G.Adj y.val x.val)) ↔ _
    exact ⟨fun h => h.2.elim id (fun hh => hh.symm),fun h => ⟨fun e => h.ne (congrArg Subtype.val (Sum.inl.inj e)),Or.inl h⟩⟩
  have sameR (x y : {w : R S // w≠⟨r,hr⟩}) : J.Adj (.inr x) (.inr y) ↔ G.Adj x.val.val y.val.val := by
    change (Sum.inr x ≠ (Sum.inr y : L S r ⊕ _) ∧ (G.Adj x.val.val y.val.val ∨ G.Adj y.val.val x.val.val)) ↔ _
    exact ⟨fun h => h.2.elim id (fun hh => hh.symm),fun h => ⟨fun e => h.ne (congrArg (fun z : {w : R S // w≠⟨r,hr⟩} => z.val.val) (Sum.inr.inj e)),Or.inl h⟩⟩
  have cross (x : L S r) (y : {w : R S // w≠⟨r,hr⟩}) : J.Adj (.inl x) (.inr y) ↔ G.Adj x.val y.val.val := by
    change (Sum.inl x ≠ (Sum.inr y : L S r ⊕ _) ∧ ((x=⟨r,Or.inl rfl⟩ ∧ G.Adj r y.val.val) ∨ (x=⟨r,Or.inl rfl⟩ ∧ G.Adj y.val.val r))) ↔ _
    constructor
    · rintro ⟨_,⟨hx,h⟩|⟨hx,h⟩⟩
      · subst x; exact h
      · subst x; exact h.symm
    · intro h
      have hx : x.val=r := by
        by_contra he
        exact sep x.val (x.property.resolve_left he) y.val.val (fun he' => y.property (Subtype.ext he')) y.val.property h
      exact ⟨by simp,Or.inl ⟨Subtype.ext hx,by simpa only [←hx] using h⟩⟩
  refine ⟨{toEquiv:=Equiv.ofBijective (scatter hr) (scatter_bij hr),map_rel_iff':=?_}⟩
  rintro (x|x) (y|y)
  · exact (sameL _ _).symm
  · exact (cross _ _).symm
  · exact (G.adj_comm ..).trans ((cross _ _).symm.trans (J.adj_comm ..))
  · exact (sameR _ _).symm

theorem split (G : SimpleGraph V) (r : V) (hg : G.Connected) (ho : ∃ x : V, x≠r)
    (hcut : ¬(G.induce ({r}ᶜ : Set V)).Connected) :
    ∃ H K : RootedGraph, valid H ∧ valid K ∧ Fintype.card H.V < Fintype.card V ∧
      Fintype.card K.V < Fintype.card V ∧ Nonempty (G ≃g graph_glue_at_root H.graph K.graph H.root K.root) := by
  classical
  obtain ⟨S,hr,⟨a,ha⟩,⟨b,hbr,hbs⟩,hs⟩ := shores G r ho hcut
  let H := legr G S r
  let K := regr G S r hr
  obtain ⟨e⟩ := glue_iso G S r hr hs
  have hc := e.connected_iff.mpr hg
  have hh := (graph_glue_rooted_set_connected_iff H.graph K.graph H.root K.root Set.univ (by trivial)).1
    ((full_iff _).2 hc)
  change (H.graph.induce Set.univ).Connected ∧ (K.graph.induce Set.univ).Connected at hh
  have hH : valid H := ⟨(full_iff _).1 hh.1,⟨⟨a,Or.inr ha⟩,fun h => hr ((show a=r from congrArg Subtype.val h) ▸ ha)⟩⟩
  have hK : valid K := ⟨(full_iff _).1 hh.2,⟨⟨b,hbs⟩,fun h => hbr (congrArg Subtype.val h)⟩⟩
  exact ⟨H,K,hH,hK,Fintype.card_subtype_lt (p:=fun x => x=r ∨ x∈S) (not_or.mpr ⟨hbr,hbs⟩),
    Fintype.card_subtype_lt (p:=fun x => x∉S) (not_not.mpr ha),⟨e.symm⟩⟩
end CutPeripheral1491
end

section
namespace CutPeripheral1491
open CycleCut1491 CycleCut1491.Word
variable {V : Type} [Fintype V] [DecidableEq V]

theorem protected_shores (G : SimpleGraph V) (r : V) (U : Finset V) (hu : U.Nonempty)
    (hrU : r ∉ U) (hU : (G.induce (U : Set V)).Connected)
    (hcut : ¬(G.induce ({r}ᶜ : Set V)).Connected) :
    ∃ S : Finset V, r ∉ S ∧ S.Nonempty ∧ Disjoint S U ∧ (G.induce (S : Set V)).Connected ∧
      (∀ x ∈ S, ∀ y, y≠r → y ∉ S → ¬ G.Adj x y) := by
  classical
  obtain ⟨a,ha⟩ := hu
  have har : a≠r := fun h => hrU (h ▸ ha)
  let D := G.induce ({r}ᶜ : Set V)
  let ai : ({r}ᶜ : Set V) := ⟨a,har⟩
  obtain ⟨b,hb⟩ : ∃ b, ¬D.Reachable ai b := by
    by_contra! h; exact hcut ((SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨ai,h⟩)
  let side (x : V) : Prop := ∃ h : x≠r, D.Reachable b ⟨x,h⟩
  let S := Finset.univ.filter side
  have mem (x : V) : x∈S ↔ side x := by simp [S]
  have hbS : b.val∈S := (mem _).2 ⟨b.property,.refl _⟩
  have hsU : (U : Set V) ⊆ ({r}ᶜ : Set V) := fun x hx h => hrU ((show x=r from h) ▸ hx)
  let incl := G.induceHomOfLE hsU
  have disj : Disjoint S U := by
    apply Finset.disjoint_left.mpr
    intro x hx hxU
    obtain ⟨hr,hh⟩ := (mem _).1 hx
    have hpath := (hU (⟨a,ha⟩ : (U : Set V)) ⟨x,hxU⟩).map incl.toHom
    change D.Reachable ai ⟨x,hr⟩ at hpath
    exact hb (hpath.trans hh.symm)
  have rc (z w : ({r}ᶜ : Set V)) (p : D.Walk z w) (hz : D.Reachable b z) :
      (G.induce (S : Set V)).Reachable ⟨z.val,(mem _).2 ⟨z.property,hz⟩⟩
        ⟨w.val,(mem _).2 ⟨w.property,hz.trans p.reachable⟩⟩ := by
    induction p with
    | nil => exact .refl _
    | cons h p ih =>
      apply SimpleGraph.Reachable.trans _ (ih (hz.trans h.reachable))
      exact SimpleGraph.Adj.reachable (show G.Adj _ _ from h)
  have hcon : (G.induce (S : Set V)).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
    refine ⟨⟨b.val,hbS⟩,fun w => ?_⟩
    obtain ⟨hr,⟨p⟩⟩ := (mem w.val).1 w.property
    exact rc b ⟨w.val,hr⟩ p (.refl _)
  refine ⟨S,fun h => ?_,⟨b.val,hbS⟩,disj,hcon,?_⟩
  · obtain ⟨h',_⟩ := (mem r).1 h; exact h' rfl
  · intro x hx y hy hys hxy
    obtain ⟨hx',hw⟩ := (mem x).1 hx
    have hstep : D.Adj (⟨x,hx'⟩ : ({r}ᶜ : Set V)) ⟨y,hy⟩ := hxy
    exact hys ((mem y).2 ⟨hy,hw.trans hstep.reachable⟩)

end CutPeripheral1491
end

section
namespace CutPeripheral1491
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
end CutPeripheral1491
end

section
namespace CutPeripheral1491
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
end CutPeripheral1491
end

section
namespace CutPeripheral1491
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
end CutPeripheral1491

namespace CutPeripheral1491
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
end CutPeripheral1491
end

section
namespace CutPeripheral1491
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

end CutPeripheral1491
end

section
namespace CutPeripheral1491
open CycleCut1491
variable {V : Type} [Fintype V] [DecidableEq V]

theorem furthest_core (G : SimpleGraph V) (hg : G.Connected) (s : V)
    (existsHeavy : ∃ B : Finset V, Heavy G B) :
    ∃ (B : Finset V) (f : V → V), Heavy G B ∧ (∀ x,f x∈B) ∧ (∀ u∈B,f u=u) ∧
      (∀ u∈B,(G.induce {x | f x=u}).Connected) ∧
      (∀ x y,G.Adj x y → f x≠f y → x∈B ∧ y∈B) ∧
      (∀ u∈B, u∈cuts G ↔ ∃ x, x≠u ∧ f x=u) ∧
      (∀ y,f y≠f s → G.dist s (f s) < G.dist s y) ∧
      (∀ C : Finset V, Heavy G C → C≠B → ∀y∈C,f y=f s) := by
  classical
  let family := Finset.univ.filter (Heavy G)
  have mem (B : Finset V) : B∈family ↔ Heavy G B := by simp [family]
  obtain ⟨B0,h0⟩ := existsHeavy
  obtain ⟨B,hh,hbest⟩ := Finset.exists_max_image family (depth G s) ⟨B0,(mem _).2 h0⟩
  obtain ⟨hB,hports⟩ := (mem _).1 hh
  obtain ⟨f,hm,hf,hc,hx,hcut⟩ := maximal_core_structure G hg B hB.1 hB.2
  have far (y : V) (h : f y≠f s) : G.dist s (f s) < G.dist s y := farther G hg B f hm hf hx s y (Ne.symm h)
  refine ⟨B,f,⟨hB,hports⟩,hm,hf,hc,hx,hcut,far,?_⟩
  intro C hC hne
  obtain ⟨x,him,hout⟩ : ∃x∈C,x∉B := by
    by_contra! h
    exact hne ((hC.1.2 B h hB.1).symm)
  have same := monochrome G B C hC.1.1 f hm hf hx x him hout
  intro y hy
  by_contra hys
  have hBn : B.Nonempty := ⟨f s,hm s⟩
  have hCn : C.Nonempty := ⟨x,him⟩
  let z := closest G s C hCn
  have hz : z∈C := (closest_spec G s C hCn).1
  have he : f z≠f s := fun e => hys ((same y hy).trans ((same z hz).symm.trans e))
  have lt := far z he
  have low := (closest_spec G s B hBn).2 _ (hm s)
  have high := hbest C ((mem _).2 hC)
  simp only [depth,dif_pos hBn,dif_pos hCn] at high
  exact (not_lt_of_ge (high.trans low)) lt

end CutPeripheral1491
end

section
namespace CutPeripheral1491
open CycleCut1491
variable {V : Type} [Fintype V] [DecidableEq V]
theorem peripheral_blocks_simple (G : SimpleGraph V) (hg : G.Connected) (s : V)
    (hs : ∃ S : Finset V, Nonseparable G S ∧ 3 ≤ (S ∩ cuts G).card) :
    ∃ (B : Finset V) (f : V → V), Heavy G B ∧ (∀x,f x∈B) ∧ (∀u∈B,f u=u) ∧
      (∀u∈B,(G.induce {x | f x=u}).Connected) ∧
      (∀x y,G.Adj x y → f x≠f y → x∈B ∧ y∈B) ∧
      (∀u∈B,u∈cuts G ↔ ∃ x,x≠u ∧ f x=u) ∧
      (∀ C : Finset V, MaxBlock G C → C≠B → (∃x∈C, f x≠f s) → (C ∩ cuts G).card ≤ 2) := by
  obtain ⟨S,hS,hcard⟩ := hs
  obtain ⟨B0,hsub,h0⟩ := extend_maximal G S hS
  have hh : Heavy G B0 := ⟨h0,hcard.trans (Finset.card_le_card (by
    intro v hv; exact Finset.mem_inter.mpr ⟨hsub (Finset.mem_inter.mp hv).1,(Finset.mem_inter.mp hv).2⟩))⟩
  obtain ⟨B,f,hB,hm,hf,hc,hx,hcut,_,hrest⟩ := furthest_core G hg s ⟨B0,hh⟩
  refine ⟨B,f,hB,hm,hf,hc,hx,hcut,?_⟩
  rintro C hC hne ⟨x,hxC,hne'⟩
  by_contra! h
  exact hne' (hrest C ⟨hC,h⟩ hne x hxC)
end CutPeripheral1491
end

theorem cut_branching_block_has_simple_outer_branches_for_any_anchor {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hg : G.Connected) (s : V)
    (hs : ∃ S : Finset V, CutPeripheral1491.Nonseparable G S ∧ 3 ≤ (S ∩ CycleCut1491.cuts G).card) :
    ∃ (B : Finset V) (f : V → V), CutPeripheral1491.Heavy G B ∧ (∀x,f x∈B) ∧ (∀u∈B,f u=u) ∧
      (∀u∈B,(G.induce {x | f x=u}).Connected) ∧
      (∀x y,G.Adj x y → f x≠f y → x∈B ∧ y∈B) ∧
      (∀u∈B,u∈CycleCut1491.cuts G ↔ ∃ x,x≠u ∧ f x=u) ∧
      (∀ C : Finset V, CutPeripheral1491.MaxBlock G C → C≠B → (∃x∈C, f x≠f s) → (C ∩ CycleCut1491.cuts G).card ≤ 2) := by exact CutPeripheral1491.peripheral_blocks_simple G hg s hs

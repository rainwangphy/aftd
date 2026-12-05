import AFTD.Prelude
import AFTD.Kb.Tcs.CutVertexIffMemberOfTwoMaximalBlocks
import AFTD.Kb.Tcs.CutBranchingBlockHasSimpleOuterBranchesForAnyAnchor
import AFTD.Kb.Tcs.CutMaximalBlockVertexIncidenceIsTree
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.Support

/-!
# cut_peripheral_inner_block_tree_has_spanning_path_from_its_port

Topic: graphs   Node: 0f7079ed0a91

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

At an outward port of a peripheral branching block, assume every other block in that fiber has at most two global cuts. If a cut shared by two two-port blocks never belongs to a third block, the entire induced incidence tree of cut vertices and inner blocks on this arm is a simple path starting at the core port.
-/

section
namespace CutPeripheral1491
variable {V : Type} [Fintype V] [DecidableEq V]

theorem prune_leaves {W : Type} (G : SimpleGraph W) (S T : Set W) (sub : T⊆S) (hn : T.Nonempty)
    (hc : (G.induce S).Connected)
    (leaf : ∀ x∈S,x∉T → ∀a∈S,∀b∈S,G.Adj x a → G.Adj x b → a=b) :
    (G.induce T).Connected := by
  classical
  have lift {a b : S} (w : (G.induce S).Walk a b) (hp : w.IsPath) (ha : a.val∈T) (hb : b.val∈T) :
      (G.induce T).Reachable ⟨a.val,ha⟩ ⟨b.val,hb⟩ := by
    induction w with
    | nil => exact .refl _
    | @cons a b c hab p ih =>
      obtain ⟨hpp,hout⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).1 hp
      by_cases h : b.val∈T
      · exact (SimpleGraph.Adj.reachable (show (G.induce T).Adj ⟨a.val,ha⟩ ⟨b.val,h⟩ from hab)).trans (ih hpp h hb)
      · cases p with
        | nil => exact (h hb).elim
        | @cons b d c hbd q =>
          have he := leaf b.val b.property h a.val a.property d.val d.property hab.symm hbd
          have eq : a=d := Subtype.ext he
          exact (hout (by rw [eq]; simp)).elim
  obtain ⟨root,hr⟩ := hn
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨⟨root,hr⟩,fun v => ?_⟩
  obtain ⟨p⟩ := hc (⟨root,sub hr⟩ : S) ⟨v.val,sub v.property⟩
  exact lift p.toPath.val p.toPath.property hr v.property
end CutPeripheral1491
end

section
namespace CutPeripheral1491
open CycleCut1491
variable {V : Type} [Fintype V] [DecidableEq V]

def cutNodes (G : SimpleGraph V) : Set (Node G)
  | .inl u => u∈cuts G
  | .inr _ => True

def innerNodes (G : SimpleGraph V) : Set (Node G)
  | .inl u => u∈cuts G
  | .inr B => 2 ≤ (B.val ∩ cuts G).card

noncomputable abbrev innerTree (G : SimpleGraph V) := (incidence G).induce (innerNodes G)

theorem inner_tree (G : SimpleGraph V) (hg : G.Connected) (hn : 2 ≤ Fintype.card V)
    (hcut : (cuts G).Nonempty) : (innerTree G).IsTree := by
  classical
  let I := incidence G
  obtain ⟨u,hu⟩ := hcut
  have hI := incidence_tree G hg
  have non : (cutNodes G).Nonempty := ⟨.inl u,hu⟩
  have h1 : (I.induce (cutNodes G)).Connected := by
    apply prune_leaves I Set.univ (cutNodes G) (Set.subset_univ _) non (I.induceUnivIso.connected_iff.mpr hI.connected)
    rintro (x|B) _ hx a _ b _ ha hb
    · cases a with
      | inl a => exact ha.elim
      | inr A =>
        cases b with
        | inl b => exact hb.elim
        | inr B =>
          by_contra h
          exact hx ((incidence_cut G hg hn x).2 ⟨A,B,fun he => h (congrArg Sum.inr he),ha,hb⟩)
    · exact (hx trivial).elim
  have sub : innerNodes G ⊆ cutNodes G := by rintro (x|B) h; exact h; trivial
  refine ⟨prune_leaves I (cutNodes G) (innerNodes G) sub ⟨.inl u,hu⟩ h1 ?_,hI.isAcyclic.induce _⟩
  rintro (x|A) hx h a ha b hb h1 h2
  · exact (h hx).elim
  · cases a with
    | inr _ => exact h1.elim
    | inl a =>
      cases b with
      | inr _ => exact h2.elim
      | inl b =>
        have few : (A.val ∩ cuts G).card ≤ 1 := by change ¬2 ≤ _ at h; omega
        exact congrArg Sum.inl (Finset.card_le_one.1 few a (Finset.mem_inter.mpr ⟨h1,ha⟩)
          b (Finset.mem_inter.mpr ⟨h2,hb⟩))

end CutPeripheral1491
end

section
namespace CutPeripheral1491
open CycleCut1491
variable {V : Type} [Fintype V] [DecidableEq V]

def TerminalCut (G : SimpleGraph V) (u : V) : Prop :=
  u∈cuts G ∧ (∃! B : Block G, u∈B.val ∧ 2 ≤ (B.val ∩ cuts G).card) ∧
    ∃ C : Block G,u∈C.val ∧ (C.val ∩ cuts G).card=1

theorem cut_has_leaf_block (G : SimpleGraph V) (hg : G.Connected) (hn : 2 ≤ Fintype.card V)
    (u : V) (hu : u∈cuts G) (one : ∃! B : Block G,u∈B.val ∧ 2 ≤ (B.val ∩ cuts G).card) :
    TerminalCut G u := by
  refine ⟨hu,one,?_⟩
  obtain ⟨B,hB,uniq⟩ := one
  obtain ⟨C,D,hne,hC,hD⟩ := (incidence_cut G hg hn u).1 hu
  have not_both : ¬ (2 ≤ (C.val ∩ cuts G).card ∧ 2 ≤ (D.val ∩ cuts G).card) :=
    fun h => hne ((uniq C ⟨hC,h.1⟩).trans (uniq D ⟨hD,h.2⟩).symm)
  have finish (Z : Block G) (hZ : u∈Z.val) (hlt : ¬2 ≤ (Z.val ∩ cuts G).card) :
      (Z.val ∩ cuts G).card=1 := by
    have pos := Finset.card_pos.mpr (show (Z.val ∩ cuts G).Nonempty from ⟨u,Finset.mem_inter.mpr ⟨hZ,hu⟩⟩)
    omega
  by_cases h : 2 ≤ (C.val ∩ cuts G).card
  · exact ⟨D,hD,finish D hD (fun hd => not_both ⟨h,hd⟩)⟩
  · exact ⟨C,hC,finish C hC h⟩

theorem terminal_inner_cut (G : SimpleGraph V) (hg : G.Connected) (hn : 2 ≤ Fintype.card V)
    (hc : 2 ≤ (cuts G).card) : ∃u v : V, u≠v ∧ TerminalCut G u ∧ TerminalCut G v := by
  classical
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hc
  let T := innerTree G
  let ix (z : V) (hz : z∈cuts G) : innerNodes G := ⟨Sum.inl z,hz⟩
  haveI : Nontrivial (innerNodes G) := ⟨⟨ix a ha,ix b hb,fun h => hab (Sum.inl.inj (congrArg Subtype.val h))⟩⟩
  have tree := inner_tree G hg hn ⟨a,ha⟩
  obtain ⟨s,t,hnst,hs,ht⟩ := tree.exists_ne_and_degree_eq_one
  have which (z : innerNodes G) (hz : T.degree z=1) :
      ∃ u : V,z.val=.inl u ∧ TerminalCut G u := by
    obtain ⟨w,hw,un⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hz
    rcases z with ⟨u|B,hu⟩
    · rcases w with ⟨v|B,hB⟩
      · exact hw.elim
      · refine ⟨u,rfl,cut_has_leaf_block G hg hn u hu ⟨B,⟨hw,hB⟩,?_⟩⟩
        rintro C ⟨hc,hcard⟩
        have eq := un (⟨.inr C,hcard⟩ : innerNodes G) hc
        exact Sum.inr.inj (congrArg Subtype.val eq)
    · obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (show 2 ≤ (B.val ∩ cuts G).card from hu)
      have ex := un (ix x (Finset.mem_inter.mp hx).2) (Finset.mem_inter.mp hx).1
      have ey := un (ix y (Finset.mem_inter.mp hy).2) (Finset.mem_inter.mp hy).1
      exact (ne (Sum.inl.inj (congrArg Subtype.val (ex.trans ey.symm)))).elim
  obtain ⟨u,hu,hU⟩ := which s hs
  obtain ⟨v,hv,hV⟩ := which t ht
  exact ⟨u,v,fun he => hnst (Subtype.ext (hu.trans ((congrArg Sum.inl he).trans hv.symm))),hU,hV⟩
end CutPeripheral1491
end

section
namespace CutPeripheral1491
open CycleCut1491
variable {V : Type} [Fintype V] [DecidableEq V]

structure Outer (G : SimpleGraph V) where
  block : Block G
  port : V
  mem : port∈block.val
  iscut : port∈cuts G
  label : V → V
  image : ∀x,label x∈block.val
  fixed : ∀x∈block.val,label x=x
  cross : ∀x y,G.Adj x y → label x≠label y → x∈block.val ∧ y∈block.val
  small : ∀C : Block G,C≠block → (∃x∈C.val,label x=port) → (C.val ∩ cuts G).card ≤ 2

def side {G : SimpleGraph V} (O : Outer G) : Set (Node G)
  | .inl x => O.label x=O.port
  | .inr C => C≠O.block ∧ ∃x∈C.val,O.label x=O.port

noncomputable abbrev part {G : SimpleGraph V} (O : Outer G) := (innerTree G).induce {n | side O n.val}
abbrev start {G : SimpleGraph V} (O : Outer G) : {n : innerNodes G // side O n.val} :=
  ⟨⟨.inl O.port,O.iscut⟩,O.fixed _ O.mem⟩

theorem uniform_side {G : SimpleGraph V} (O : Outer G) (C : Block G) (hs : side O (.inr C)) :
    ∀y∈C.val,O.label y=O.port := by
  obtain ⟨x,hx,hout⟩ : ∃x∈C.val,x∉O.block.val := by
    by_contra! sub
    exact hs.1 (Subtype.ext (C.property.2 _ sub O.block.property.1).symm)
  have same := monochrome G O.block.val C.val C.property.1 O.label O.image O.fixed O.cross x hx hout
  obtain ⟨w,hw,eq⟩ := hs.2
  exact fun y hy => (same y hy).trans ((same w hw).symm.trans eq)

theorem unique_boundary_connected {W : Type*} (H : SimpleGraph W) (hg : H.Connected) (S : Set W) (r : S)
    (boundary : ∀x∈S,∀y,y∉S → H.Adj x y → x=r.val) : (H.induce S).Connected := by
  classical
  let f (v : W) : S := if h:v∈S then ⟨v,h⟩ else r
  have fix (x : S) : f x.val=x := by simp [f,x.property]
  have step (v w : W) (a : H.Adj v w) : f v=f w ∨ (H.induce S).Adj (f v) (f w) := by
    by_cases hv : v∈S
    · by_cases hw : w∈S
      · right; simp only [f,dif_pos hv,dif_pos hw]; exact a
      · left; apply Subtype.ext; simpa only [f,dif_pos hv,dif_neg hw] using boundary _ hv _ hw a
    · by_cases hw : w∈S
      · left; apply Subtype.ext; simpa only [f,dif_neg hv,dif_pos hw] using (boundary _ hw _ hv a.symm).symm
      · left; simp [f,hv,hw]
  have walk {x y} (p : H.Walk x y) : (H.induce S).Reachable (f x) (f y) := by
    induction p with
    | nil => exact .refl _
    | cons h _ ih => rcases step _ _ h with eq|ad; rwa [eq]; exact ad.reachable.trans ih
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨r,fun y => ?_⟩
  obtain ⟨p⟩ := hg r.val y.val
  simpa only [fix] using walk p

theorem part_tree {G : SimpleGraph V} (O : Outer G) (hg : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (part O).IsTree := by
  have ht := inner_tree G hg hn ⟨O.port,O.iscut⟩
  refine ⟨unique_boundary_connected (innerTree G) ht.connected _ (start O) ?_,ht.isAcyclic.induce _⟩
  rintro ⟨x|C,hx⟩ h ⟨y|D,hy⟩ hout hadj
  · exact hadj.elim
  · by_cases hd : D=O.block
    · subst D
      have he : x=O.port := (O.fixed x hadj).symm.trans h
      exact Subtype.ext (congrArg Sum.inl he)
    · exact (hout ⟨hd,⟨x,hadj,h⟩⟩).elim
  · exact (hout (uniform_side O C h y hadj)).elim
  · exact hadj.elim
end CutPeripheral1491
end

section
namespace CutPeripheral1491
open CycleCut1491
variable {V : Type} [Fintype V] [DecidableEq V]
def NoMiddle (G : SimpleGraph V) : Prop :=
  ∀ x : V,∀ B C : Block G,B≠C → x∈B.val → x∈C.val →
    (B.val ∩ cuts G).card=2 → (C.val ∩ cuts G).card=2 →
    ∀ D : Block G,x∈D.val → D=B ∨ D=C

abbrev ArmNode {G : SimpleGraph V} (O : Outer G) := {n : innerNodes G // side O n.val}

theorem outer_ext {G : SimpleGraph V} {O : Outer G} {a b : ArmNode O} (he : a.val.val=b.val.val) :
    a=b := Subtype.ext (Subtype.ext he)

theorem block_neighbor {G : SimpleGraph V} (O : Outer G) (q : ArmNode O) (x : V)
    (h : (incidence G).Adj (.inl x) q.val.val) :
    ∃ C : Block G,q.val.val=.inr C ∧ x∈C.val ∧ (C.val ∩ cuts G).card=2 ∧ C≠O.block := by
  rcases q with ⟨⟨y|C,hy⟩,hs⟩
  · exact h.elim
  · exact ⟨C,rfl,h,Nat.le_antisymm (O.small C hs.1 hs.2) hy,hs.1⟩

theorem cut_neighbor {G : SimpleGraph V} (O : Outer G) (q : ArmNode O) (C : Block G)
    (h : (incidence G).Adj (.inr C) q.val.val) :
    ∃ x : V,q.val.val=.inl x ∧ x∈C.val ∩ cuts G := by
  rcases q with ⟨⟨x|B,hx⟩,hs⟩
  · exact ⟨x,rfl,Finset.mem_inter.mpr ⟨h,hx⟩⟩
  · exact h.elim

theorem three_in_two {S : Finset V} (hS : S.card ≤ 2) {x y z : V} (hx : x∈S) (hy : y∈S) (hz : z∈S) :
    x=y ∨ x=z ∨ y=z := by
  by_contra! hh
  have sub : {x,y,z}⊆S := by
    intro v hv; simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> assumption
  have h := Finset.card_le_card sub
  simp [hh.1,hh.2.1,hh.2.2] at h
  omega

theorem outer_degrees {G : SimpleGraph V} (O : Outer G) (no : NoMiddle G) (v a b c : ArmNode O)
    (ha : (part O).Adj v a) (hb : (part O).Adj v b) (hc : (part O).Adj v c) : a=b ∨ a=c ∨ b=c := by
  rcases v with ⟨⟨x|B,hx⟩,hv⟩
  · obtain ⟨A,ea,xa,ca,_⟩ := block_neighbor O a x ha
    obtain ⟨D,eb,xb,cb,_⟩ := block_neighbor O b x hb
    obtain ⟨E,ec,xc,cc,_⟩ := block_neighbor O c x hc
    by_cases eq : A=D
    · exact Or.inl (outer_ext (ea.trans ((congrArg Sum.inr eq).trans eb.symm)))
    · rcases no x A D eq xa xb ca cb E xc with he|he
      · exact Or.inr (Or.inl (outer_ext (ea.trans ((congrArg Sum.inr he.symm).trans ec.symm))))
      · exact Or.inr (Or.inr (outer_ext (eb.trans ((congrArg Sum.inr he.symm).trans ec.symm))))
  · obtain ⟨x,ea,xa⟩ := cut_neighbor O a B ha
    obtain ⟨y,eb,xb⟩ := cut_neighbor O b B hb
    obtain ⟨z,ec,xc⟩ := cut_neighbor O c B hc
    rcases three_in_two (O.small B hv.1 hv.2) xa xb xc with eq|eq|eq
    · exact Or.inl (outer_ext (ea.trans ((congrArg Sum.inl eq).trans eb.symm)))
    · exact Or.inr (Or.inl (outer_ext (ea.trans ((congrArg Sum.inl eq).trans ec.symm))))
    · exact Or.inr (Or.inr (outer_ext (eb.trans ((congrArg Sum.inl eq).trans ec.symm))))

theorem outer_start {G : SimpleGraph V} (O : Outer G) (no : NoMiddle G) (a b : ArmNode O)
    (ha : (part O).Adj (start O) a) (hb : (part O).Adj (start O) b) : a=b := by
  obtain ⟨A,ea,xa,ca,na⟩ := block_neighbor O a O.port ha
  obtain ⟨D,eb,xb,cb,nb⟩ := block_neighbor O b O.port hb
  by_cases eq : A=D
  · exact outer_ext (ea.trans ((congrArg Sum.inr eq).trans eb.symm))
  · exact ((no O.port A D eq xa xb ca cb O.block O.mem).elim (fun h => na h.symm) (fun h => nb h.symm)).elim
end CutPeripheral1491
end

section
namespace CutPeripheral1491
variable {W : Type} [Fintype W] [DecidableEq W]

theorem path_contains_shorter_end (G : SimpleGraph W)
    (degree : ∀a x y z,G.Adj a x → G.Adj a y → G.Adj a z → x=y ∨ x=z ∨ y=z)
    {a b : W} (p : G.Walk a b) (hp : p.IsPath) {c : W} (q : G.Walk a c) (hq : q.IsPath)
    (len : q.length ≤ p.length)
    (next : ∀x y,G.Adj a x → G.Adj a y → x∈p.support → y∈q.support → x=y) : c∈p.support := by
  induction p generalizing c with
  | nil =>
    cases q with
    | nil => simp
    | cons a q => simp at len
  | @cons a b v h p ih =>
    cases q with
    | nil => simp
    | @cons a d w k q =>
      have he : b=d := next b d h k (by simp) (by simp)
      subst d
      obtain ⟨hP,haP⟩ := (SimpleGraph.Walk.cons_isPath_iff ..).1 hp
      obtain ⟨hQ,haQ⟩ := (SimpleGraph.Walk.cons_isPath_iff ..).1 hq
      have shorter : q.length ≤ p.length := by simpa using len
      have step (x y) (hx : G.Adj b x) (hy : G.Adj b y) (xp : x∈p.support) (yq : y∈q.support) : x=y := by
        rcases degree b a x y h.symm hx hy with he|he|he
        · exact (haP (he ▸ xp)).elim
        · exact (haQ (he ▸ yq)).elim
        · exact he
      exact List.mem_cons_of_mem _ (ih hP q hQ shorter step)

theorem spanning_path_from_leaf (G : SimpleGraph W) (hg : G.Connected) (r : W)
    (degree : ∀a x y z,G.Adj a x → G.Adj a y → G.Adj a z → x=y ∨ x=z ∨ y=z)
    (leaf : ∀x y,G.Adj r x → G.Adj r y → x=y) :
    ∃(v : W) (p : G.Walk r v),p.IsPath ∧ ∀z : W,z∈p.support := by
  classical
  let possible (i : ℕ) := ∃(v : W) (p : G.Walk r v),p.IsPath ∧ p.length=i
  have bound {v : W} (p : G.Walk r v) (h : p.IsPath) : p.length ≤ Fintype.card W := by
    have hh := h.support_nodup.length_le_card
    simpa using (show p.length ≤ Fintype.card W from by rw [SimpleGraph.Walk.length_support] at hh; omega)
  have zero : possible 0 := ⟨r,.nil,by simp,rfl⟩
  obtain ⟨v,p,hp,hlen⟩ := Nat.findGreatest_spec (P:=possible) (Nat.zero_le (Fintype.card W)) zero
  refine ⟨v,p,hp,fun z => ?_⟩
  obtain ⟨q,hq⟩ := hg.exists_isPath r z
  have hz : q.length ≤ p.length := hlen ▸ Nat.le_findGreatest (P:=possible) (bound q hq) ⟨z,q,hq,rfl⟩
  exact path_contains_shorter_end G degree p hp q hq hz (fun x y h1 h2 _ _ => leaf x y h1 h2)
end CutPeripheral1491
end

section
namespace CutPeripheral1491
open CycleCut1491
variable {V : Type} [Fintype V] [DecidableEq V]

theorem peripheral_inner_arm_is_path {G : SimpleGraph V} (O : Outer G) (hg : G.Connected)
    (hn : 2 ≤ Fintype.card V) (no : NoMiddle G) :
    (part O).IsTree ∧ ∃(v : ArmNode O) (p : (part O).Walk (start O) v),
      p.IsPath ∧ ∀z : ArmNode O,z∈p.support := by
  classical
  have tree := part_tree O hg hn
  exact ⟨tree,spanning_path_from_leaf (part O) tree.connected (start O) (outer_degrees O no) (outer_start O no)⟩
end CutPeripheral1491
end

theorem cut_peripheral_inner_block_tree_has_spanning_path_from_its_port {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (O : CutPeripheral1491.Outer G) (hg : G.Connected)
    (hn : 2 ≤ Fintype.card V) (no : CutPeripheral1491.NoMiddle G) :
    (CutPeripheral1491.part O).IsTree ∧ ∃(v : CutPeripheral1491.ArmNode O) (p : (CutPeripheral1491.part O).Walk (CutPeripheral1491.start O) v),
      p.IsPath ∧ ∀z : CutPeripheral1491.ArmNode O,z∈p.support := by exact CutPeripheral1491.peripheral_inner_arm_is_path O hg hn no

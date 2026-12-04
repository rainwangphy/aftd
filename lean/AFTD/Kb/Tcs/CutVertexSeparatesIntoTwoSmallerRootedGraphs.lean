import AFTD.Prelude
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.GraphGlueRootedSetConnectedIff
import AFTD.Kb.Tcs.GraphGlueRightVertex
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V

/-!
# cut_vertex_separates_into_two_smaller_rooted_graphs

Topic: graphs   Node: 9ad132b8c7da

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

Splitting a connected finite graph at any cut vertex gives an explicit one-vertex gluing of two smaller nontrivial connected induced sides.
-/

section
namespace CutSeparator1491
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
end CutSeparator1491
end

theorem cut_vertex_separates_into_two_smaller_rooted_graphs {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : V) (hg : G.Connected) (ho : ∃ x : V, x≠r)
    (hcut : ¬(G.induce ({r}ᶜ : Set V)).Connected) :
    ∃ H K : CycleCut1491.Word.RootedGraph, CycleCut1491.Word.valid H ∧ CycleCut1491.Word.valid K ∧ Fintype.card H.V < Fintype.card V ∧
      Fintype.card K.V < Fintype.card V ∧ Nonempty (G ≃g graph_glue_at_root H.graph K.graph H.root K.root) := by exact CutSeparator1491.split G r hg ho hcut

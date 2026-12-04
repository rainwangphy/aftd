import AFTD.Prelude
import AFTD.Kb.Tcs.CutVertexSeparatesIntoTwoSmallerRootedGraphs
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.GraphGlueRightVertex
import AFTD.Kb.Tcs.GraphGlueRootedSetConnectedIff
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G

/-!
# cut_vertex_split_preserving_connected_marked_set

Topic: graphs   Node: 2c26429af340

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

At a cut vertex, any specified nonempty connected marked set avoiding that vertex can be kept intact on one side. The other open side is a single connected component after deletion, and the full graph is the gluing of both induced sides.
-/

section
namespace CutSeparator1491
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

/-- Peeling one component preserves the specified connected set in the retained induced side. -/
theorem protected_split (G : SimpleGraph V) (r : V) (hg : G.Connected) (U : Finset V)
    (hu : U.Nonempty) (hrU : r ∉ U) (hU : (G.induce (U : Set V)).Connected)
    (hcut : ¬(G.induce ({r}ᶜ : Set V)).Connected) :
    ∃ (S : Finset V) (hr : r∉S), S.Nonempty ∧ Disjoint S U ∧ (G.induce (S : Set V)).Connected ∧
      valid (legr G S r) ∧ valid (regr G S r hr) ∧
      Fintype.card (legr G S r).V < Fintype.card V ∧ Fintype.card (regr G S r hr).V < Fintype.card V ∧
      Nonempty (G ≃g graph_glue_at_root (legr G S r).graph (regr G S r hr).graph
        (legr G S r).root (regr G S r hr).root) := by
  classical
  obtain ⟨S,hr,hs,hdis,hconn,hsep⟩ := protected_shores G r U hu hrU hU hcut
  let H := legr G S r
  let K := regr G S r hr
  obtain ⟨e⟩ := glue_iso G S r hr hsep
  have hh := (graph_glue_rooted_set_connected_iff H.graph K.graph H.root K.root Set.univ (by trivial)).1
    ((full_iff _).2 (e.connected_iff.mpr hg))
  change (H.graph.induce Set.univ).Connected ∧ (K.graph.induce Set.univ).Connected at hh
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := hu
  have hbr : b≠r := fun h => hrU (h ▸ hb)
  have hbs : b∉S := fun h => Finset.disjoint_left.mp hdis h hb
  have hH : valid H := ⟨(full_iff _).1 hh.1,⟨⟨a,Or.inr ha⟩,fun h => hr ((show a=r from congrArg Subtype.val h) ▸ ha)⟩⟩
  have hK : valid K := ⟨(full_iff _).1 hh.2,⟨⟨b,hbs⟩,fun h => hbr (congrArg Subtype.val h)⟩⟩
  exact ⟨S,hr,⟨a,ha⟩,hdis,hconn,hH,hK,Fintype.card_subtype_lt (p:=fun x => x=r ∨ x∈S) (not_or.mpr ⟨hbr,hbs⟩),
    Fintype.card_subtype_lt (p:=fun x => x∉S) (not_not.mpr ha),⟨e.symm⟩⟩
end CutSeparator1491
end

theorem cut_vertex_split_preserving_connected_marked_set {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : V) (hg : G.Connected) (U : Finset V)
    (hu : U.Nonempty) (hrU : r ∉ U) (hU : (G.induce (U : Set V)).Connected)
    (hcut : ¬(G.induce ({r}ᶜ : Set V)).Connected) :
    ∃ (S : Finset V) (hr : r∉S), S.Nonempty ∧ Disjoint S U ∧ (G.induce (S : Set V)).Connected ∧
      CycleCut1491.Word.valid (CutSeparator1491.legr G S r) ∧ CycleCut1491.Word.valid (CutSeparator1491.regr G S r hr) ∧
      Fintype.card (CutSeparator1491.legr G S r).V < Fintype.card V ∧ Fintype.card (CutSeparator1491.regr G S r hr).V < Fintype.card V ∧
      Nonempty (G ≃g graph_glue_at_root (CutSeparator1491.legr G S r).graph (CutSeparator1491.regr G S r hr).graph
        (CutSeparator1491.legr G S r).root (CutSeparator1491.regr G S r hr).root) := by exact CutSeparator1491.protected_split G r hg U hu hrU hU hcut

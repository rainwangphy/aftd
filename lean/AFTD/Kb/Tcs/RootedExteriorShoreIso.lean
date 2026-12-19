import AFTD.Prelude
import AFTD.Kb.Tcs.CutVertexSeparatesIntoTwoSmallerRootedGraphs
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.GraphGlueAtRoot

/-!
# rooted_exterior_shore_iso

Topic: graphs   Node: ccc12fde2a83

Provenance: helper lemma. Helper for OP-3620, the proposed weighted rooted chain minimum. Uses the rooted graphs and block operations developed for arXiv:2612.00029, Conjecture 1, and the terminal prefix work on OP-2743.

Given two shores separated by a vertex r, the gluing of the induced shores including r is isomorphic to the original graph with the glued vertex mapped to r.
-/

open CycleCut1491 CycleCut1491.Word CutSeparator1491 in
theorem rooted_exterior_shore_iso {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (r : V) (hr : r∉S)
    (sep : ∀ x ∈ S, ∀ y, y≠r → y∉S → ¬ G.Adj x y) :
    ∃ e : graph_glue_at_root (legr G S r).graph (regr G S r hr).graph
      (legr G S r).root (regr G S r hr).root ≃g G, e (Sum.inl (legr G S r).root) = r := by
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
  refine ⟨{toEquiv:=Equiv.ofBijective (scatter hr) (scatter_bij hr),map_rel_iff':=?_},rfl⟩
  rintro (x|x) (y|y)
  · exact (sameL _ _).symm
  · exact (cross _ _).symm
  · exact (G.adj_comm ..).trans ((cross _ _).symm.trans (J.adj_comm ..))
  · exact (sameR _ _).symm

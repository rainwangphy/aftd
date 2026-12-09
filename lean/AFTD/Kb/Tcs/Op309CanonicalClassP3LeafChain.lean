import AFTD.Prelude
import AFTD.Kb.Tcs.Op309CanonicalStepJoinsP3Leaves
import AFTD.Kb.Tcs.Op309CanonicalPaddedPortClasses
import AFTD.Kb.Tcs.Op309PaddedAlmostStarPortGraphValid
import AFTD.Kb.Tcs.Op309SelectedEdgeGraph

/-!
# op309_canonical_class_p3_leaf_chain

Topic: graphs   Node: ae7cdd3ae7e1

Provenance: helper lemma. Helper for op309_acyclic_leaf_interaction_acyclic_source (OP-309 almost-star port route).

In a cubic graph whose selected components are P3s, with a valid and canonical padded port map q: any two unselected edges of the same q-class are joined by a chain of unselected edges of that class in which consecutive edges are distinct and end at the two leaves a, b of one selected P3 (a, c, b). So a class is a trail through P3s, entered and left at their leaves.
-/

theorem op309_canonical_class_p3_leaf_chain
    {V A : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset G.edgeSet) (Q : SimpleGraph A) (q : Sum G.edgeSet (V × Fin 3) → A)
    (hcub : ∀ v, (G.neighborSet v).ncard = 3)
    (hd : ∀ v : V, (R.filter fun e => v ∈ e.1).card ≤ 2)
    (hiso : ∀ e ∈ R, ∃ f ∈ R, G.lineGraph.Adj e f)
    (h22 : ∀ e ∈ R, ¬ ∃ a b : V, e.1 = s(a,b) ∧ (R.filter fun e => a ∈ e.1).card = 2 ∧
      (R.filter fun e => b ∈ e.1).card = 2)
    (hval : op309_padded_almost_star_port_graph_valid G R Q q)
    (hcan : op309_canonical_padded_port_classes G R q)
    (e f : G.edgeSet) (he : e ∉ R) (hf : f ∉ R) (hq : q (.inl e) = q (.inl f)) :
    Relation.ReflTransGen
      (fun x y : G.edgeSet =>
        x ∉ R ∧ y ∉ R ∧ q (.inl x) = q (.inl y) ∧ x ≠ y ∧
        ∃ a c b : V, a ∈ x.1 ∧ b ∈ y.1 ∧ [a,c,b].Nodup ∧
          s(a,c) ∈ R.image Subtype.val ∧ s(c,b) ∈ R.image Subtype.val ∧
          (R.filter fun e => a ∈ e.1).card = 1 ∧ (R.filter fun e => c ∈ e.1).card = 2 ∧
          (R.filter fun e => b ∈ e.1).card = 1) e f := by
  classical
  have h := hcan e f he hf hq
  clear hf hq
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hstep ih =>
    obtain ⟨hx, hy, hxy, a, b, hax, hby, hca, -, hreach⟩ := hstep
    by_cases hne : x = y
    · exact hne ▸ ih
    · obtain ⟨c, h1, h2, h3, h4, h5, h6⟩ := op309_canonical_step_joins_p3_leaves G R Q q hcub hd
        hiso h22 hval x y hx hy hxy hne a b hax hby hca hreach
      exact ih.tail ⟨hx, hy, hxy, hne, a, c, b, hax, hby, h1, h2, h3, h4, h5, h6⟩

import AFTD.Prelude
import AFTD.Kb.Tcs.CapacitatedTree
import AFTD.Kb.Tcs.AbelianGroupTreeCutSparsifierPolyTimeAlgorithm

/-!
# not_abelian_group_polynomial_tree_cut_sparsifier

Topic: algorithms   Node: 0468dce4ea7d

Provenance: original. Related work: refutes `abelian_group_polynomial_tree_cut_sparsifier`

The statement `abelian_group_polynomial_tree_cut_sparsifier` is false: The statement asserts `Nonempty AbelianGroupTreeCutSparsifierPolyTimeAlgorithm`. The structure `AbelianGroupTreeCutSparsifierPolyTimeAlgorithm` has a field `sparsify : (G : Type) → [AddCommGroup G] → [Fintype G] → [DecidableEq G] → (G → ℚ) → CapacitatedTree G × ℕ`. Evaluating this on the trivial group `G = PUnit` requires an element of `CapacitatedTree PUnit`. In `CapacitatedTree V`, `leaf : V ↪ VT` is an embedding and `is_leaf : ∀ u, tree.degree u = 1 ↔ ∃ v, leaf v = u`. For `V = PUnit`, this demands that `tree` has exactly one vertex of degree 1. But by basic graph theory, any finite tree on ≥ 2 vertices has at least two leaves of degree 1 (`SimpleGraph.IsTree.exists_ne_and_degree_eq_one`), while a single-vertex tree has degree 0. Hence `CapacitatedTree PUnit` is empty (`IsEmpty (CapacitatedTree PUnit)`), making the structure uninhabited and the theorem false.
-/

theorem not_abelian_group_polynomial_tree_cut_sparsifier : ¬ (Nonempty AbelianGroupTreeCutSparsifierPolyTimeAlgorithm) := by
  rintro ⟨alg⟩
  have h_empty : IsEmpty (CapacitatedTree PUnit) := by
    refine ⟨fun T => ?_⟩
    let _ : Fintype T.VT := T.fintypeVT
    let _ : DecidableEq T.VT := T.decEqVT
    let _ : DecidableRel T.tree.Adj := T.decAdj
    by_cases hnt : Nontrivial T.VT
    · obtain ⟨u, v, huv, hu, hv⟩ := @SimpleGraph.IsTree.exists_ne_and_degree_eq_one T.VT T.tree hnt _ _ T.is_tree
      have hu' := (T.is_leaf u).mp hu
      have hv' := (T.is_leaf v).mp hv
      obtain ⟨⟨⟩, rfl⟩ := hu'
      obtain ⟨⟨⟩, rfl⟩ := hv'
      exact huv rfl
    · have : Subsingleton T.VT := not_nontrivial_iff_subsingleton.mp hnt
      obtain ⟨u⟩ : Nonempty T.VT := T.is_tree.nonempty
      have hu : ∃ v : PUnit, T.leaf v = u := ⟨PUnit.unit, Subsingleton.elim _ _⟩
      have hdeg : T.tree.degree u = 1 := (T.is_leaf u).mpr hu
      have hdeg0 : T.tree.neighborFinset u = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        have : w = u := Subsingleton.elim w u
        subst this
        exact T.tree.irrefl hw
      have hdeg' : T.tree.degree u = 0 := by
        unfold SimpleGraph.degree
        rw [hdeg0, Finset.card_empty]
      rw [hdeg'] at hdeg
      exact zero_ne_one hdeg
  exact h_empty.false (alg.sparsify PUnit (fun _ => 0)).1

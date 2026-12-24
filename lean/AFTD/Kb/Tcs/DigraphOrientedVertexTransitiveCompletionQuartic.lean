import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphIsOriented
import AFTD.Kb.Tcs.DigraphIsVertexTransitive
import AFTD.Kb.Tcs.DigraphIsSubgraphOf
import AFTD.Kb.Tcs.DigraphOrientedCyclicCompletionQuadratic
import AFTD.Kb.Tcs.DigraphHasInducedCopy

/-!
# digraph_oriented_vertex_transitive_completion_quartic

Topic: graphs   Node: 1e128a93591f

Provenance: helper lemma. OP-297, Question 4.2 of arXiv:2610.18600, https://arxiv.org/html/2610.18600v1 . Requested quartic consequence of the stronger cyclic quadratic construction. Includes the empty graph in the knowledge-base convention for vertex transitivity.

For any finite type V and oriented digraph G on V, there is a finite type W and an oriented vertex-transitive digraph H on W containing G as a subgraph, with |W| ≤ 4 |V|⁴.
-/

theorem digraph_oriented_vertex_transitive_completion_quartic
    {V : Type*} [Fintype V] (G : Digraph V) (hG : digraph_is_oriented G) :
    ∃ (W : Type) (_ : Fintype W) (H : Digraph W), digraph_is_oriented H ∧
      digraph_is_vertex_transitive H ∧ digraph_is_subgraph_of G H ∧
      Fintype.card W ≤ 4 * Fintype.card V ^ 4 := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with he | hk
  · let : IsEmpty V := Fintype.card_eq_zero_iff.mp he
    refine ⟨Fin 0, inferInstance, ⟨fun _ _ => False⟩, fun _ _ h => h.elim,
      fun x => Fin.elim0 x, ⟨isEmptyElim, fun a => isEmptyElim a, fun a => isEmptyElim a⟩, ?_⟩
    simp
  obtain ⟨n, hn, bound, _, H, hO, hT, _, hs, _⟩ :=
    digraph_oriented_cyclic_completion_quadratic G hG hk
  let : NeZero n := ⟨hn.ne'⟩
  refine ⟨ZMod n, inferInstance, H, hO, hT, hs, ?_⟩
  rw [ZMod.card]
  calc
    n ≤ 2 * Fintype.card V * (2 * Fintype.card V - 1) := bound
    _ ≤ 2 * Fintype.card V * (2 * Fintype.card V) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = 4 * Fintype.card V ^ 2 := by ring
    _ ≤ 4 * Fintype.card V ^ 4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by decide))

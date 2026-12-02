import AFTD.Prelude

/-!
# sparse_indegree_five_digraph_may_have_only_constant_stable_coloring

Topic: graphs   Node: e6e51242c3b8

Provenance: helper lemma.

A directed multigraph can have indegree at most five and strictly fewer than five times |S|−1 induced arcs on every nontrivial vertex set, yet have no nonconstant coloring with at most two opposing in-neighbors per vertex.
-/

open Finset
open scoped Classical

set_option maxRecDepth 5000

theorem sparse_indegree_five_digraph_may_have_only_constant_stable_coloring :
  ∃ w : Fin 2 → Fin 2 → ℕ,
    (∀ i, w i i = 0) ∧
    (∀ i, (∑ j : Fin 2, w j i) ≤ 5) ∧
    (∀ S : Finset (Fin 2), 2 ≤ S.card →
      (∑ i ∈ S, ∑ j ∈ S, w i j) < 5 * (S.card - 1)) ∧
    (∀ f : Fin 2 → Bool, f 0 ≠ f 1 → ∃ v : Fin 2,
      2 < ∑ u : Fin 2, (if f u ≠ f v then w u v else 0)) := by
  refine ⟨fun i j => if i = 0 ∧ j = 1 then 3 else 0, ?_, ?_, ?_, ?_⟩ <;> decide

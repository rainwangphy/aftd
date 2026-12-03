import AFTD.Prelude

/-!
# cut_vertex_minimum_target_obstruction_graph

Topic: graphs   Node: 5167db39cf0a

Provenance: helper lemma. A test of the minimum-root target rule toward arXiv:2612.00029, Conjecture 1.

The seven-vertex minimal core with pendant-edge bundles of sizes four, five and six at its three roots.
-/

def cut_vertex_minimum_target_obstruction_graph : SimpleGraph (Fin 22) :=
  SimpleGraph.fromRel fun u v =>
    (u.val = 0 ∧ v.val = 1) ∨ (u.val = 0 ∧ v.val = 5) ∨
    (u.val = 0 ∧ v.val = 6) ∨ (u.val = 1 ∧ v.val = 2) ∨
    (u.val = 2 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 4) ∨
    (u.val = 3 ∧ v.val = 6) ∨ (u.val = 4 ∧ v.val = 5) ∨
    (u.val = 0 ∧ 7 ≤ v.val ∧ v.val < 11) ∨
    (u.val = 2 ∧ 11 ≤ v.val ∧ v.val < 16) ∨
    (u.val = 4 ∧ 16 ≤ v.val ∧ v.val < 22)

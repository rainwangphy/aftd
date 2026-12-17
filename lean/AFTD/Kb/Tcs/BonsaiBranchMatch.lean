import AFTD.Prelude

/-!
# bonsai_branch_match

Topic: combinatorics   Node: a4e660abbbec

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Corollary 7.7. Auxiliary step for comparing hook moments by the sizes of omitted descendant subtrees.

A permutation matches the entire descendant branch at x when it preserves and reflects every ancestor row whose index is an inclusive descendant of x, on all vertices.
-/

def bonsai_branch_match {n : ℕ} (A B : Fin n → Fin n → Prop)
    (e : Equiv.Perm (Fin n)) (x : Fin n) : Prop := ∀ u, A x u → ∀ v, A u v ↔ B (e u) (e v)

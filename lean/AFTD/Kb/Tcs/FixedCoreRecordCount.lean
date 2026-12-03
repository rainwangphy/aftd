import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreLeafSpan

/-!
# fixed_core_record_count

Topic: graphs   Node: f7b23a6a7697

Provenance: formalization of a published result. Source: Fangyuan Lin, What random subtree lengths reveal about trees, §§2 and 4, Theorem 4.2 and Conjecture 4.4, https://arxiv.org/html/2612.02091v1. Evans and Lanoue, Recovering a tree from the lengths of subtrees spanned by a randomly chosen sequence of leaves.

For implicit natural v,m, a simple graph K on Fin v, an attachment function a : Fin m → Fin v and a record w : ℕ → ℕ, this natural number is the cardinality of the finset of all permutations p of Fin m for which fixed_core_leaf_span K a p j equals w(j) for every natural j with 2≤j≤m. Arguments outside that range impose no constraint.
-/

noncomputable def fixed_core_record_count {v m : ℕ} (K : SimpleGraph (Fin v))
    (a : Fin m → Fin v) (w : ℕ → ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Equiv.Perm (Fin m) =>
    ∀ j : ℕ, 2 ≤ j → j ≤ m → fixed_core_leaf_span K a p j = w j)).card

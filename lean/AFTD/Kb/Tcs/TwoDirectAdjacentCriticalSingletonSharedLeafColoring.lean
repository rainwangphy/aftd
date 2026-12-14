import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneSharpEdgeBoundAtMostOneEdgeBetweenNoncubicVertices
import AFTD.Kb.Tcs.TwoImmuneBipartiteCubicSideSharpEdgeBound
import AFTD.Kb.Tcs.TwoDirectOneCriticalSideHasColoring

/-!
# two_direct_adjacent_critical_singleton_shared_leaf_coloring

Topic: graphs   Node: a6d3ea0cf2d4

Provenance: helper lemma.

With adjacent direct edges and singleton critical-set intersection, one shared leaf on the other direct edge and at least two leaves at the common endpoint suffice for a nontrivial incidence coloring.
-/

open scoped Classical in
theorem two_direct_adjacent_critical_singleton_shared_leaf_coloring {H L : Type} [DecidableEq H] [DecidableEq L] (C A B : Finset H) (N : H → Finset L) (a b c : H) (ac : a ∈ C) (bc : b ∈ C) (cc : c ∈ C) (ab : a ≠ b) (bc' : b ≠ c) (Asub : A ⊆ C) (Bsub : B ⊆ C) (aA : a ∈ A) (bA : b ∈ A) (cB : c ∈ B) (bB : b ∈ B) (cA : c ∉ A) (aB : a ∉ B) (inter : A ∩ B = {b}) (criticalA : (∑ i ∈ A, (N i).card) + 3 = (A.biUnion N).card + 5 * (A.card - 1)) (criticalB : (∑ i ∈ B, (N i).card) + 3 = (B.biUnion N).card + 5 * (B.card - 1)) (overlap : 1 ≤ (N b ∩ N c).card) (bdegree : 2 ≤ (N b).card) (terminal : ∀ S ⊆ C, 2 ≤ S.card → (∑ i ∈ S, (N i).card) + 2 * (if a ∈ S ∧ b ∈ S then 1 else 0) + 2 * (if b ∈ S ∧ c ∈ S then 1 else 0) < (S.biUnion N).card + 5 * (S.card - 1)) : ∃ (R : Set H) (T : Set L), (∃ i ∈ C, i ∈ R) ∧ (∃ i ∈ C, i ∉ R) ∧ ∀ i ∈ C, ImmuneOne2092.errors N R T i + ImmuneOne2092.penalty R a b i + ImmuneOne2092.penalty R b c i ≤ 2 := by
  exact two_direct_one_critical_side_has_coloring C A N a b b c Asub aA bA bc cc ab
    (Or.inl ⟨bA, cA⟩) criticalA terminal

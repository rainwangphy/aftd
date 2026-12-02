import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneSharpEdgeBoundAtMostOneEdgeBetweenNoncubicVertices
import AFTD.Kb.Tcs.TwoDirectOneCriticalSideHasColoring

/-!
# two_direct_tight_two_critical_sets_have_coloring

Topic: graphs   Node: 6000074d25cc

Provenance: helper lemma.

A tight terminal two-edge incidence system has a valid nontrivial coloring when both choices of opposite direct-edge pins have the only possible critical Hall obstruction.
-/

open scoped Classical in
theorem two_direct_tight_two_critical_sets_have_coloring {H L : Type} [DecidableEq H] [DecidableEq L] (C A B : Finset H) (N : H → Finset L) (a b c d : H) (ac : a ∈ C) (bc : b ∈ C) (cc : c ∈ C) (dc : d ∈ C) (ab : a ≠ b) (cd : c ≠ d) (Asub : A ⊆ C) (Bsub : B ⊆ C) (aA : a ∈ A) (bA : b ∈ A) (cB : c ∈ B) (dB : d ∈ B) (splitA : (c ∈ A ∧ d ∉ A) ∨ (d ∈ A ∧ c ∉ A)) (splitB : (a ∈ B ∧ b ∉ B) ∨ (b ∈ B ∧ a ∉ B)) (criticalA : (∑ i ∈ A, (N i).card) + 3 = (A.biUnion N).card + 5 * (A.card - 1)) (criticalB : (∑ i ∈ B, (N i).card) + 3 = (B.biUnion N).card + 5 * (B.card - 1)) (tight : (∑ i ∈ C, (N i).card) + 5 = (C.biUnion N).card + 5 * (C.card - 1)) (terminal : ∀ S ⊆ C, 2 ≤ S.card → (∑ i ∈ S, (N i).card) + 2 * (if a ∈ S ∧ b ∈ S then 1 else 0) + 2 * (if c ∈ S ∧ d ∈ S then 1 else 0) < (S.biUnion N).card + 5 * (S.card - 1)) : ∃ (R : Set H) (T : Set L), (∃ i ∈ C, i ∈ R) ∧ (∃ i ∈ C, i ∉ R) ∧ ∀ i ∈ C, ImmuneOne2092.errors N R T i + ImmuneOne2092.penalty R a b i + ImmuneOne2092.penalty R c d i ≤ 2 := by
  exact two_direct_one_critical_side_has_coloring C A N a b c d Asub aA bA cc dc ab splitA criticalA terminal

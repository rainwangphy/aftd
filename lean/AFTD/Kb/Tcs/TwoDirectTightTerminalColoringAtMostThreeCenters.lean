import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneSharpEdgeBoundAtMostOneEdgeBetweenNoncubicVertices
import AFTD.Kb.Tcs.TwoDirectTerminalIncidenceColoring

/-!
# two_direct_tight_terminal_coloring_at_most_three_centers

Topic: graphs   Node: e168a6a299b7

Provenance: helper lemma.

A tight terminal system with two direct edges has a valid nontrivial coloring when it has at most three centers.
-/

theorem two_direct_tight_terminal_coloring_at_most_three_centers {H L : Type} [DecidableEq H] [DecidableEq L] (C : Finset H) (N : H → Finset L) (a b c d : H) (ac : a ∈ C) (bc : b ∈ C) (cc : c ∈ C) (dc : d ∈ C) (ab : a ≠ b) (cd : c ≠ d) (small : C.card ≤ 3) (terminal : ∀ S ⊆ C, 2 ≤ S.card → 3 * (∑ i ∈ S, (N i).card) + 7 * (if a ∈ S ∧ b ∈ S then 1 else 0) + 7 * (if c ∈ S ∧ d ∈ S then 1 else 0) < 3 * (S.biUnion N).card + 15 * (S.card - 1)) (tight : 3 * (∑ i ∈ C, (N i).card) + 14 + 1 = 3 * (C.biUnion N).card + 15 * (C.card - 1)) : ∃ (R : Set H) (B : Set L), (∃ i ∈ C, i ∈ R) ∧ (∃ i ∈ C, i ∉ R) ∧ ∀ i ∈ C, ImmuneOne2092.errors N R B i + ImmuneOne2092.penalty R a b i + ImmuneOne2092.penalty R c d i ≤ 2 := by
  refine two_direct_terminal_incidence_coloring C N a b c d ac bc cc dc ab cd (fun l => ?_) terminal
  exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) small

import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneSharpEdgeBoundAtMostOneEdgeBetweenNoncubicVertices
import AFTD.Kb.Tcs.TwoDirectGlobalIncidenceColoringFromRepeatedIncidenceBudget

/-!
# two_direct_sparse_coloring_from_tight_terminal_cases

Topic: graphs   Node: dc09cf8914b4

Provenance: helper lemma.

The full strict-budget two-direct-edge coloring reduces to terminal systems with weighted slack exactly one.
-/

open scoped Classical
def op2092_tight_terminal_coloring_property : Prop :=
  ∀ {H L : Type} [DecidableEq H] [DecidableEq L] (C : Finset H) (N : H → Finset L) (a b c d : H) (ac : a ∈ C) (bc : b ∈ C) (cc : c ∈ C) (dc : d ∈ C) (ab : a ≠ b) (cd : c ≠ d) (rank : ∀ l, (C.filter (fun i => l ∈ N i)).card ≤ 3) (terminal : ∀ S ⊆ C, 2 ≤ S.card → 3 * (∑ i ∈ S, (N i).card) + 7 * (if a ∈ S ∧ b ∈ S then 1 else 0) + 7 * (if c ∈ S ∧ d ∈ S then 1 else 0) < 3 * (S.biUnion N).card + 15 * (S.card - 1)) (tight : 3 * (∑ i ∈ C, (N i).card) + 14 + 1 = 3 * (C.biUnion N).card + 15 * (C.card - 1)), ∃ (R : Set H) (B : Set L), (∃ i ∈ C, i ∈ R) ∧ (∃ i ∈ C, i ∉ R) ∧ ∀ i ∈ C, ImmuneOne2092.errors N R B i + ImmuneOne2092.penalty R a b i + ImmuneOne2092.penalty R c d i ≤ 2

theorem two_direct_sparse_coloring_from_tight_terminal_cases
  (tight_cases : op2092_tight_terminal_coloring_property)
  {H L : Type} [DecidableEq H] [DecidableEq L]
  (C : Finset H) (N : H → Finset L) (a b c d : H)
  (ac : a ∈ C) (bc : b ∈ C) (cc : c ∈ C) (dc : d ∈ C) (ab : a ≠ b) (cd : c ≠ d)
  (rank : ∀ l, (C.filter (fun i => l ∈ N i)).card ≤ 3)
  (budget : 3 * (∑ i ∈ C, (N i).card) + 14 <
    3 * (C.biUnion N).card + 15 * (C.card - 1)) :
  ∃ (R : Set H) (B : Set L), (∃ i ∈ C, i ∈ R) ∧ (∃ i ∈ C, i ∉ R) ∧
    ∀ i ∈ C, ImmuneOne2092.errors N R B i +
      ImmuneOne2092.penalty R a b i + ImmuneOne2092.penalty R c d i ≤ 2 := by
  apply two_direct_global_incidence_coloring_from_repeated_incidence_budget C N a b c d ac bc cc dc
  unfold ImmuneOne2092.live
  split_ifs <;> omega

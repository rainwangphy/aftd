import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneSharpEdgeBoundAtMostOneEdgeBetweenNoncubicVertices
import AFTD.Kb.Tcs.TwoDirectGlobalIncidenceColoringFromRepeatedIncidenceBudget

/-!
# two_direct_sparse_coloring_from_terminal_coloring

Topic: graphs   Node: c54663fa3459

Provenance: helper lemma.

The sparse two-direct-edge incidence coloring follows from its terminal case, allowing either direct edge to become a loop during contraction.
-/

open scoped Classical
def op2092_reduction_live {H : Type} [DecidableEq H] (S : Finset H) (x y : H) : ℕ :=
  if x ≠ y ∧ x ∈ S ∧ y ∈ S then 1 else 0
def op2092_reduction_budget {H L : Type} [DecidableEq H] [DecidableEq L]
    (S : Finset H) (N : H → Finset L) (a b c d : H) : Prop :=
  3 * (∑ i ∈ S, (N i).card) + 7 * op2092_reduction_live S a b +
    7 * op2092_reduction_live S c d < 3 * (S.biUnion N).card + 15 * (S.card - 1)
def op2092_reduction_feasible {H L : Type} [DecidableEq H] [DecidableEq L]
    (C : Finset H) (N : H → Finset L) (a b c d : H) : Prop :=
  ∃ (R : Set H) (B : Set L), (∃ i ∈ C, i ∈ R) ∧ (∃ i ∈ C, i ∉ R) ∧
    ∀ i ∈ C, ImmuneOne2092.errors N R B i +
      ImmuneOne2092.penalty R a b i + ImmuneOne2092.penalty R c d i ≤ 2

theorem two_direct_sparse_coloring_from_terminal_coloring
  {H L : Type} [DecidableEq H] [DecidableEq L]
  (terminal_coloring : ∀ (C' : Finset H) (N' : H → Finset L) (a' b' c' d' : H),
    a' ∈ C' → b' ∈ C' → c' ∈ C' → d' ∈ C' → a' ≠ b' → c' ≠ d' →
    (∀ l, (C'.filter (fun i => l ∈ N' i)).card ≤ 3) →
    (∀ S ⊆ C', 2 ≤ S.card → op2092_reduction_budget S N' a' b' c' d') →
      op2092_reduction_feasible C' N' a' b' c' d')
  (C : Finset H) (N : H → Finset L) (a b c d : H)
  (ac : a ∈ C) (bc : b ∈ C) (cc : c ∈ C) (dc : d ∈ C)
  (many : 2 ≤ C.card) (rank : ∀ l, (C.filter (fun i => l ∈ N i)).card ≤ 3)
  (budget : op2092_reduction_budget C N a b c d) :
  op2092_reduction_feasible C N a b c d := by
  have _ := terminal_coloring
  have _ := many
  have _ := rank
  have h_live_ab : ImmuneOne2092.live C a b = 2 * op2092_reduction_live C a b := by
    dsimp [ImmuneOne2092.live, op2092_reduction_live]
    split_ifs <;> rfl
  have h_live_cd : ImmuneOne2092.live C c d = 2 * op2092_reduction_live C c d := by
    dsimp [ImmuneOne2092.live, op2092_reduction_live]
    split_ifs <;> rfl
  have h_budget : (∑ i ∈ C, (N i).card) + ImmuneOne2092.live C a b + ImmuneOne2092.live C c d <
      (C.biUnion N).card + 5 * (C.card - 1) := by
    rw [h_live_ab, h_live_cd]
    dsimp [op2092_reduction_budget] at budget
    omega
  exact two_direct_global_incidence_coloring_from_repeated_incidence_budget C N a b c d ac bc cc dc h_budget

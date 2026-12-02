import AFTD.Prelude
import AFTD.Kb.Tcs.TwoDirectFiveLeafNonendpointColoringIfNoPartner
import AFTD.Kb.Tcs.TwoDirectTerminalFiveLeafRowHasNoPartner
import AFTD.Kb.Tcs.TwoImmuneSharpEdgeBoundAtMostOneEdgeBetweenNoncubicVertices

/-!
# two_direct_terminal_five_leaf_nonendpoint_has_coloring

Topic: graphs   Node: f6df5c8cbaa3

Provenance: helper lemma.

A terminal rank-three incidence system has a valid nontrivial coloring if a center outside the direct edges has exactly five incident leaves.
-/

open Finset
open scoped Classical
set_option maxHeartbeats 1000000

theorem two_direct_terminal_five_leaf_nonendpoint_has_coloring
    {H L : Type} [DecidableEq H] [DecidableEq L]
    (C : Finset H) (N : H → Finset L) (v a b c d : H) (vc : v ∈ C)
    (many : 2 ≤ C.card) (degree : (N v).card = 5)
    (rank : ∀ l, (C.filter (fun i => l ∈ N i)).card ≤ 3)
    (terminal : ∀ S ⊆ C, 2 ≤ S.card →
      3 * (∑ i ∈ S, (N i).card) +
        7 * (if a ∈ S ∧ b ∈ S then 1 else 0) +
        7 * (if c ∈ S ∧ d ∈ S then 1 else 0) <
      3 * (S.biUnion N).card + 15 * (S.card - 1))
    (av : a ≠ v) (bv : b ≠ v) (cv : c ≠ v) (dv : d ≠ v) :
    ∃ (R : Set H) (B : Set L), (∃ i ∈ C, i ∈ R) ∧ (∃ i ∈ C, i ∉ R) ∧
      ∀ i ∈ C, ImmuneOne2092.errors N R B i +
        ImmuneOne2092.penalty R a b i + ImmuneOne2092.penalty R c d i ≤ 2 := by
  have no_partner := two_direct_terminal_five_leaf_row_has_no_partner C N v a b c d vc degree terminal
  exact two_direct_five_leaf_nonendpoint_coloring_if_no_partner C N v a b c d vc many degree rank no_partner av bv cv dv

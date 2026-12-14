import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneSharpEdgeBoundAtMostOneEdgeBetweenNoncubicVertices

/-!
# two_direct_four_shared_leaves_opposite_saturates_centers

Topic: graphs   Node: 951acc0aec05

Provenance: helper lemma.

If two oppositely colored centers share at least four leaves in a valid coloring, each already has two mismatched leaves, so neither can afford a crossing direct edge.
-/

theorem two_direct_four_shared_leaves_opposite_saturates_centers {H L : Type} [DecidableEq H] [DecidableEq L] (N : H → Finset L) (R : Set H) (B : Set L) (a b c d v w : H) (vr : v ∈ R) (wr : w ∉ R) (common : 4 ≤ (N v ∩ N w).card) (vcap : ImmuneOne2092.errors N R B v + ImmuneOne2092.penalty R a b v + ImmuneOne2092.penalty R c d v ≤ 2) (wcap : ImmuneOne2092.errors N R B w + ImmuneOne2092.penalty R a b w + ImmuneOne2092.penalty R c d w ≤ 2) : ImmuneOne2092.errors N R B v = 2 ∧ ImmuneOne2092.errors N R B w = 2 ∧ ImmuneOne2092.penalty R a b v = 0 ∧ ImmuneOne2092.penalty R c d v = 0 ∧ ImmuneOne2092.penalty R a b w = 0 ∧ ImmuneOne2092.penalty R c d w = 0 := by
  classical
  have hv : ImmuneOne2092.errors N R B v = ((N v).filter (fun l => l ∉ B)).card := by
    simp [ImmuneOne2092.errors, vr]
  have hw : ImmuneOne2092.errors N R B w = ((N w).filter (fun l => l ∈ B)).card := by
    simp [ImmuneOne2092.errors, wr]
  have hkey : (N v ∩ N w).card ≤ ImmuneOne2092.errors N R B v + ImmuneOne2092.errors N R B w := by
    rw [hv, hw]
    have hsum := Finset.card_filter_add_card_filter_not (s := N v ∩ N w) (p := fun l => l ∈ B)
    have h1 : ((N v ∩ N w).filter (fun l => l ∈ B)).card ≤ ((N w).filter (fun l => l ∈ B)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_right)
    have h2 : ((N v ∩ N w).filter (fun l => l ∉ B)).card ≤ ((N v).filter (fun l => l ∉ B)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_left)
    omega
  omega

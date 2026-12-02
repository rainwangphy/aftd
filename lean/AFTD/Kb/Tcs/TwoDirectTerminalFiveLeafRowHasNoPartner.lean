import AFTD.Prelude

/-!
# two_direct_terminal_five_leaf_row_has_no_partner

Topic: graphs   Node: 3ae7de31470e

Provenance: helper lemma.

Terminal two-edge sparsity prevents any other center from containing all the leaves of a five-leaf center.
-/

open Finset
open scoped Classical
set_option maxHeartbeats 1000000

theorem two_direct_terminal_five_leaf_row_has_no_partner
    {H L : Type} [DecidableEq H] [DecidableEq L]
    (C : Finset H) (N : H → Finset L) (v a b c d : H) (vc : v ∈ C)
    (degree : (N v).card = 5)
    (terminal : ∀ S ⊆ C, 2 ≤ S.card →
      3 * (∑ i ∈ S, (N i).card) +
        7 * (if a ∈ S ∧ b ∈ S then 1 else 0) +
        7 * (if c ∈ S ∧ d ∈ S then 1 else 0) <
      3 * (S.biUnion N).card + 15 * (S.card - 1)) :
    ∀ w ∈ C, w ≠ v → ¬ N v ⊆ N w := by
  classical
  intro w wc wv sub
  let S : Finset H := {v, w}
  have sc : S ⊆ C := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact vc
    · exact wc
  have two : S.card = 2 := by simp [S, Ne.symm wv]
  have sum : (∑ i ∈ S, (N i).card) = (N v).card + (N w).card := by
    simp [S, Ne.symm wv]
  have union : S.biUnion N = N w := by
    simp [S, Finset.union_eq_right.mpr sub]
  have q := terminal S sc (by omega)
  rw [sum, union, two, degree] at q
  omega

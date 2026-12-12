import AFTD.Prelude

/-!
# two_direct_terminal_pair_overlap_bound

Topic: graphs   Node: 2a55cf96b1b6

Provenance: helper lemma.

Terminal sparsity bounds the overlap of any two center rows, with one seven-unit charge for each direct edge joining them.
-/

theorem two_direct_terminal_pair_overlap_bound {H L : Type} [DecidableEq H] [DecidableEq L] (C : Finset H) (N : H → Finset L) (a b c d : H) (terminal : ∀ S ⊆ C, 2 ≤ S.card → 3 * (∑ i ∈ S, (N i).card) + 7 * (if a ∈ S ∧ b ∈ S then 1 else 0) + 7 * (if c ∈ S ∧ d ∈ S then 1 else 0) < 3 * (S.biUnion N).card + 15 * (S.card - 1)) (v w : H) (vc : v ∈ C) (wc : w ∈ C) (vw : v ≠ w) : 3 * (N v ∩ N w).card + 7 * (if a ∈ ({v,w} : Finset H) ∧ b ∈ ({v,w} : Finset H) then 1 else 0) + 7 * (if c ∈ ({v,w} : Finset H) ∧ d ∈ ({v,w} : Finset H) then 1 else 0) < 15 := by
  have hsub : ({v,w} : Finset H) ⊆ C := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact vc
    · exact wc
  have hcard : ({v,w} : Finset H).card = 2 := Finset.card_pair vw
  have h := terminal ({v,w} : Finset H) hsub (by omega)
  have h' : 3 * ((N v).card + (N w).card) +
      7 * (if a ∈ ({v,w} : Finset H) ∧ b ∈ ({v,w} : Finset H) then 1 else 0) +
      7 * (if c ∈ ({v,w} : Finset H) ∧ d ∈ ({v,w} : Finset H) then 1 else 0) <
      3 * ((N v ∪ N w).card) + 15 := by
    simpa [hcard, Finset.sum_pair vw] using h
  have hunion : (N v ∪ N w).card + (N v ∩ N w).card =
      (N v).card + (N w).card := Finset.card_union_add_card_inter _ _
  omega

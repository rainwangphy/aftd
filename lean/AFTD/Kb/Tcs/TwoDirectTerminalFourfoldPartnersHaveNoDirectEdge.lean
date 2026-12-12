import AFTD.Prelude

/-!
# two_direct_terminal_fourfold_partners_have_no_direct_edge

Topic: graphs   Node: 32c6264b621b

Provenance: helper lemma.

In a terminal system, two distinct centers each sharing four leaves with a third cannot themselves be joined by either of the two direct edges.
-/

theorem two_direct_terminal_fourfold_partners_have_no_direct_edge {H L : Type} [DecidableEq H] [DecidableEq L] (C : Finset H) (N : H → Finset L) (a b c d : H) (terminal : ∀ S ⊆ C, 2 ≤ S.card → 3 * (∑ i ∈ S, (N i).card) + 7 * (if a ∈ S ∧ b ∈ S then 1 else 0) + 7 * (if c ∈ S ∧ d ∈ S then 1 else 0) < 3 * (S.biUnion N).card + 15 * (S.card - 1)) (v w z : H) (vc : v ∈ C) (wc : w ∈ C) (zc : z ∈ C) (vw : v ≠ w) (vz : v ≠ z) (wz : w ≠ z) (vw4 : 4 ≤ (N v ∩ N w).card) (vz4 : 4 ≤ (N v ∩ N z).card) : ¬ ((w = a ∧ z = b) ∨ (w = b ∧ z = a) ∨ (w = c ∧ z = d) ∨ (w = d ∧ z = c)) := by
  let S : Finset H := {v, w, z}
  have hSC : S ⊆ C := by
    intro x hx
    simp [S] at hx
    rcases hx with rfl | rfl | rfl
    · exact vc
    · exact wc
    · exact zc
  have hScard : 2 ≤ S.card := by
    simp [S, vw, vz, wz]
  have hterm := terminal S hSC hScard
  have hU : S.biUnion N = (N v ∪ N w) ∪ N z := by
    simp [S, Finset.union_assoc]
  have hsum : (∑ i ∈ S, (N i).card) = (N v).card + (N w).card + (N z).card := by
    simp [S, Finset.sum_insert, vw, vz, wz]
    omega
  have hsum8 : (S.biUnion N).card + 8 ≤ ∑ i ∈ S, (N i).card := by
    rw [hU, hsum]
    have h1 := Finset.card_union_add_card_inter (N v) (N w)
    have h2 := Finset.card_union_add_card_inter (N v ∪ N w) (N z)
    have h3 : (N v ∩ N z).card ≤ ((N v ∪ N w) ∩ N z).card := by
      apply Finset.card_le_card
      intro x hx
      rw [Finset.mem_inter] at hx ⊢
      exact ⟨Finset.mem_union_left _ hx.1, hx.2⟩
    omega
  have hScard3 : S.card = 3 := by
    simp [S, vw, vz, wz]
  rw [hScard3] at hterm
  norm_num at hterm
  rintro (⟨hwa, hzb⟩ | ⟨hwb, hza⟩ | ⟨hwc, hzd⟩ | ⟨hwd, hzc⟩)
  · have hX : (if a ∈ S ∧ b ∈ S then 7 else 0) = 7 := by
      subst w
      subst z
      simp [S]
    simp [hX] at hterm
    omega
  · have hX : (if a ∈ S ∧ b ∈ S then 7 else 0) = 7 := by
      subst w
      subst z
      simp [S]
    simp [hX] at hterm
    omega
  · have hY : (if c ∈ S ∧ d ∈ S then 7 else 0) = 7 := by
      subst w
      subst z
      simp [S]
    simp [hY] at hterm
    omega
  · have hY : (if c ∈ S ∧ d ∈ S then 7 else 0) = 7 := by
      subst w
      subst z
      simp [S]
    simp [hY] at hterm
    omega

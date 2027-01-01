import AFTD.Prelude
import AFTD.Kb.Tcs.LatticeInvolutionSupport
import AFTD.Kb.Tcs.LatticeInvolutionSupportMem
import AFTD.Kb.Tcs.IsUnconditionalLattice
import AFTD.Kb.Tcs.UnconditionalSectionCoverSupports

/-!
# unconditional_lattice_small_supports

Topic: combinatorics   Node: 81ca96146cca

Provenance: formalization of a published result. Source: OP-4707, arXiv:2612.45590, paragraph after Question 7.2, singleton and two-element supports.

For any natural d, finite bounded lattice L with Fintype instance, family s : Fin d → L ≃o L satisfying is_unconditional_lattice s, and J : Finset (Fin d) with J.Nonempty and J.card ≤ 2, there exists x : L with lattice_involution_support s x = J. No homology condition is assumed.
-/

theorem unconditional_lattice_small_supports {d : ℕ} {L : Type*} [Fintype L] [Lattice L]
    [BoundedOrder L] {s : Fin d → L ≃o L} (h : is_unconditional_lattice s)
    (J : Finset (Fin d)) (pos : J.Nonempty) (size : J.card ≤ 2) :
    ∃ x : L, lattice_involution_support s x = J := by
  classical
  have bot (I : Finset (Fin d)) : lattice_involution_support s ⊥ ⊆ I := by
    intro i hi
    exact False.elim ((lattice_involution_support_mem s ⊥ i).mp hi (map_bot (s i)))
  have top (I : Finset (Fin d)) : lattice_involution_support s ⊤ ⊆ I := by
    intro i hi
    exact False.elim ((lattice_involution_support_mem s ⊤ i).mp hi (map_top (s i)))
  obtain ⟨r, rb, rt, step⟩ := h.2.2.2 J
  have pt := Finset.card_pos.mpr pos
  have bt : (⊥ : L) < ⊤ := lt_of_le_of_ne bot_le (by
    intro e
    rw [e] at rb
    omega)
  obtain ⟨w, sw, bw, wt⟩ := (step _ _ (bot J) (top J) bt).2 (by omega)
  have win (x y : L) (sx : lattice_involution_support s x ⊆ J)
      (sy : lattice_involution_support s y ⊆ J) (bx : ⊥ < x) (xy : x < y) (yt : y < ⊤) :
      ∃ z : L, lattice_involution_support s z = J := by
    have rank (I : Finset (Fin d)) (ix : lattice_involution_support s x ⊆ I)
        (iy : lattice_involution_support s y ⊆ I) : 2 ≤ I.card := by
      obtain ⟨p, pb, pq, inc⟩ := h.2.2.2 I
      have u := (inc _ _ (bot I) ix bx).1
      have v := (inc _ _ ix iy xy).1
      have t := (inc _ _ iy (top I) yt).1
      omega
    have cov : ∀ z : L, lattice_involution_support s z ⊆ J → x < z → z < y → False := by
      intro z sz xz zy
      have t := (step _ _ (bot J) sx bx).1
      have u := (step _ _ sx sz xz).1
      have v := (step _ _ sz sy zy).1
      have p := (step _ _ sy (top J) yt).1
      omega
    rcases unconditional_section_cover_supports h sx xy cov with sub | sub
    · exact ⟨y, Finset.eq_of_subset_of_card_le sy (size.trans (rank _ sub Finset.Subset.rfl))⟩
    · exact ⟨x, Finset.eq_of_subset_of_card_le sx (size.trans (rank _ Finset.Subset.rfl sub))⟩
  by_cases lo : r ⊥ + 1 < r w
  · obtain ⟨x,sx,bx,xw⟩ := (step _ _ (bot J) sw bw).2 lo
    exact win x w sx sw bx xw wt
  by_cases hi : r w + 1 < r ⊤
  · obtain ⟨y,sy,wy,yt⟩ := (step _ _ sw (top J) wt).2 hi
    exact win w y sw sy bw wy yt
  refine ⟨w, Finset.eq_of_subset_of_card_le sw ?_⟩
  obtain ⟨p, pb, pq, inc⟩ := h.2.2.2 (lattice_involution_support s w)
  have u := (inc _ _ (bot _) Finset.Subset.rfl bw).1
  have v := (inc _ _ Finset.Subset.rfl (top _) wt).1
  omega

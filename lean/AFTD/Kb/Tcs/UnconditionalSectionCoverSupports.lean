import AFTD.Prelude
import AFTD.Kb.Tcs.LatticeInvolutionSupport
import AFTD.Kb.Tcs.LatticeInvolutionSupportMem
import AFTD.Kb.Tcs.IsUnconditionalLattice

/-!
# unconditional_section_cover_supports

Topic: combinatorics   Node: 0d530ed44296

Provenance: helper lemma. OP-4707, arXiv:2612.45590, argument following Question 7.2, applied to covers of a coordinate section.

In an unconditional lattice suppose x has support contained in J and x < y. If no element strictly between them has support contained in J, then the supports of x and y are comparable by inclusion.
-/

theorem unconditional_section_cover_supports {d : ℕ} {L : Type*} [Fintype L] [Lattice L]
    [BoundedOrder L] {s : Fin d → L ≃o L} (h : is_unconditional_lattice s)
    {J : Finset (Fin d)} {x y : L} (hx : lattice_involution_support s x ⊆ J)
    (xy : x < y) (cover : ∀ z : L, lattice_involution_support s z ⊆ J → x < z → z < y → False) :
    lattice_involution_support s x ⊆ lattice_involution_support s y ∨
    lattice_involution_support s y ⊆ lattice_involution_support s x := by
  classical
  by_cases sub : lattice_involution_support s x ⊆ lattice_involution_support s y
  · exact Or.inl sub
  right
  obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp sub
  have moved := (lattice_involution_support_mem s x i).mp hi
  have fixed : s i y = y := by
    by_contra ne
    exact hn ((lattice_involution_support_mem s y i).mpr ne)
  have up : x < x ⊔ s i x := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro eq
    have le : s i x ≤ x := sup_eq_left.mp eq.symm
    have rev := (s i).monotone le
    rw [h.1 i x] at rev
    exact moved (le_antisymm le rev)
  have low : x ⊔ s i x ≤ y := sup_le xy.le (fixed ▸ (s i).monotone xy.le)
  have small : lattice_involution_support s (x ⊔ s i x) ⊆ lattice_involution_support s x := by
    intro j hj
    rw [lattice_involution_support_mem] at hj ⊢
    intro fix
    apply hj
    rw [map_sup, h.2.1 j i x, fix]
  have same : x ⊔ s i x = y := by
    by_contra ne
    exact cover _ (small.trans hx) up (lt_of_le_of_ne low ne)
  rwa [same] at small

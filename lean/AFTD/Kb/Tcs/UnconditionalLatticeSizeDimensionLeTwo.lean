import AFTD.Prelude
import AFTD.Kb.Tcs.UnconditionalLatticeSizeOfAllSupports
import AFTD.Kb.Tcs.UnconditionalLatticeSmallSupports
import AFTD.Kb.Tcs.IsUnconditionalLattice

/-!
# unconditional_lattice_size_dimension_le_two

Topic: combinatorics   Node: 443d6deb8ed4

Provenance: helper lemma. OP-4706, immediate consequence of the small supports argument following Question 7.2 in arXiv:2612.45590 and the Section 2 count.

For any natural d at most two, an unconditional lattice on d coordinates has at least 3^d + 1 elements without a homology hypothesis.
-/

theorem unconditional_lattice_size_dimension_le_two {d : ℕ} (hd : d ≤ 2)
    {L : Type*} [Fintype L] [Lattice L] [BoundedOrder L] {s : Fin d → L ≃o L}
    (h : is_unconditional_lattice s) : 3 ^ d + 1 ≤ Fintype.card L := by
  apply unconditional_lattice_size_of_all_supports h
  intro J pos
  apply unconditional_lattice_small_supports h J pos
  exact (Finset.card_le_univ J).trans (by simpa using hd)

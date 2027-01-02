import AFTD.Prelude
import AFTD.Kb.Tcs.IsUnconditionalLattice
import AFTD.Kb.Tcs.IntervalOrderCohenMacaulay
import AFTD.Kb.Tcs.UnconditionalCmFullSupport
import AFTD.Kb.Tcs.UnconditionalLatticeSmallSupports
import AFTD.Kb.Tcs.UnconditionalLatticeSizeOfAllSupports
import AFTD.Kb.Tcs.LatticeInvolutionSupport

/-!
# unconditional_cm_lattice_size_dimension_le_three

Topic: combinatorics   Node: f237a7e62c74

Provenance: helper lemma. IN-3827. OP-4706, arXiv:2612.45590, Questions 7.1 and 7.2. The low-dimensional case given after Question 7.2.

Every unconditional lattice with the ambient interval homology condition in dimension one, two or three has at least 3^d+1 elements.
-/

theorem unconditional_cm_lattice_size_dimension_le_three {d : ℕ} (hd : 1 ≤ d) (small : d ≤ 3)
    {L : Type*} [Fintype L] [Lattice L] [BoundedOrder L] [GradeOrder ℕ L] {s : Fin d → L ≃o L}
    (h : is_unconditional_lattice s) {K : Type*} [Field K] {o : L ↪ ℕ}
    (cm : interval_order_cohen_macaulay K o) : 3 ^ d + 1 ≤ Fintype.card L := by
  apply unconditional_lattice_size_of_all_supports h
  intro J pos
  by_cases lo : J.card ≤ 2
  · exact unconditional_lattice_small_supports h J pos lo
  have eq : J = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    rw [Finset.card_univ,Fintype.card_fin]
    omega)
  rw [eq]
  exact unconditional_cm_full_support h hd cm

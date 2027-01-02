import AFTD.Prelude
import AFTD.Kb.Tcs.LatticeInvolutionSupport
import AFTD.Kb.Tcs.IsUnconditionalLattice
import AFTD.Kb.Tcs.IntervalOrderCohenMacaulay
import AFTD.Kb.Tcs.UnconditionalChainParity
import AFTD.Kb.Tcs.CmCycleOfEvenFaces
import AFTD.Kb.Tcs.SimplicialCycleRidgeExchange
import AFTD.Kb.Tcs.UnconditionalFullSupportOfFacetExchange
import AFTD.Kb.Tcs.SimplicialBoundary

/-!
# unconditional_cm_full_support

Topic: combinatorics   Node: 8c9e13cd979d

Provenance: helper lemma. IN-3827. OP-4706, arXiv:2612.45590, Questions 7.1 and 7.2. Full-support case of Question 7.2. The stronger conclusion covering every subset fails by not_unconditional_cm_all_nonempty_supports.

For every positive dimension d, any finite unconditional lattice graded by natural numbers and satisfying the interval homology condition over some field with some injective labeling has an element moved by all d involutions.
-/

open scoped Classical

theorem unconditional_cm_full_support {d : ℕ} {L : Type*} [Fintype L]
    [Lattice L] [BoundedOrder L] [GradeOrder ℕ L] {s : Fin d → L ≃o L}
    (h : is_unconditional_lattice s) (hd : 1 ≤ d)
    {K : Type*} [Field K] {o : L ↪ ℕ} (cm : interval_order_cohen_macaulay K o) :
    ∃ x : L, lattice_involution_support s x = Finset.univ := by
  obtain ⟨c,nz,valid,cycle⟩ := cm_cycle_of_even_faces cm ⊥ ⊤
    (CmCentral.trivial_section h).1 d (CmCentral.gap h)
    (fun k hk _ => unconditional_chain_parity h k hk)
  let F := Finset.univ.filter fun C => c C ≠ 0
  have mem (C : Finset L) : C ∈ F ↔ c C ≠ 0 := by simp [F]
  apply unconditional_full_support_of_facet_exchange h hd F
  · by_contra empty
    exact nz (funext fun C => by
      by_contra e
      exact empty ⟨C,(mem C).mpr e⟩)
  · exact fun C hC => valid C ((mem C).mp hC)
  · intro C hC x hx
    obtain ⟨y,hy,hz⟩ := simplicial_cycle_ridge_exchange o c cycle C ((mem C).mp hC) x hx
    exact ⟨y,hy,(mem _).mpr hz⟩

import AFTD.Prelude
import AFTD.Kb.Tcs.IsUnconditionalLattice
import AFTD.Kb.Tcs.LatticeInvolutionSupport
import AFTD.Kb.Tcs.LatticeInvolutionSupportMem
import AFTD.Kb.Tcs.IntervalOrderCohenMacaulay
import AFTD.Kb.Tcs.UnconditionalChainParity
import AFTD.Kb.Tcs.CmCycleOfEvenFaces
import AFTD.Kb.Tcs.SimplicialCycleRidgeExchange
import AFTD.Kb.Tcs.UnconditionalFacetSupportGrowth
import AFTD.Kb.Tcs.UnconditionalWeightedFlagCount
import AFTD.Kb.Tcs.SimplicialBoundary

/-!
# unconditional_cm_rank_bound

Topic: combinatorics   Node: f0d0f6e9a88a

Provenance: helper lemma. IN-3827. OP-4706, arXiv:2612.45590, Questions 7.1 and 7.2. Top cycles in the ambient lattice.

Let d≥1 and let the ambient unconditional lattice satisfy the interval homology condition over a field. For any strictly increasing natural rank function r from zero to d+1 there is a full-support interior element x such that, for m=max(r(x),d+1−r(x)), one has 9^m 5^d ≤ 5^m 3^d (|L|−1).
-/

open Finset
open scoped Classical

theorem unconditional_cm_rank_bound {d : ℕ} {L : Type*} [Fintype L]
    [Lattice L] [BoundedOrder L] [GradeOrder ℕ L] {s : Fin d → L ≃o L}
    (h : is_unconditional_lattice s) (hd : 1 ≤ d)
    {K : Type*} [Field K] {o : L ↪ ℕ} (cm : interval_order_cohen_macaulay K o)
    (r : L → ℕ) (rb : r ⊥ = 0) (rt : r ⊤ = d + 1) (mono : StrictMono r) :
    ∃ x : L, lattice_involution_support s x = univ ∧ ⊥ < x ∧ x < ⊤ ∧
      9^(max (r x) (d+1-r x)) * 5^d ≤
      5^(max (r x) (d+1-r x)) * 3^d * (Fintype.card L - 1) := by
  obtain ⟨c,nz,proper,cycle⟩ := cm_cycle_of_even_faces cm ⊥ ⊤
    (CmCentral.trivial_section h).1 d (CmCentral.gap h)
    (fun k hk _ => unconditional_chain_parity h k hk)
  let F := univ.filter fun C => c C ≠ 0
  have mem (C : Finset L) : C ∈ F ↔ c C ≠ 0 := by simp [F]
  have ne : F.Nonempty := by
    by_contra empty
    exact nz (funext fun C => by
      by_contra e
      exact empty ⟨C,(mem C).mpr e⟩)
  have valid : ∀ C ∈ F, C.card = d ∧ (∀ z ∈ C, ⊥ < z ∧ z < ⊤) ∧
      IsChain (· ≤ ·) (C : Set L) := fun C hc => proper C ((mem C).mp hc)
  have swap : ∀ C ∈ F, ∀ x ∈ C, ∃ y, y ∉ C ∧ insert y (C.erase x) ∈ F := by
    intro C hC x hx
    obtain ⟨y,hy,hz⟩ := simplicial_cycle_ridge_exchange o c cycle C ((mem C).mp hC) x hx
    exact ⟨y,hy,(mem _).mpr hz⟩
  have ne' : (F.biUnion id).Nonempty := by
    obtain ⟨C,hC⟩ := ne
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < C.card by rw [(valid _ hC).1]; exact hd)
    exact ⟨x,mem_biUnion.mpr ⟨C,hC,hx⟩⟩
  obtain ⟨x,hx,maximal⟩ := exists_max_image (F.biUnion id)
    (fun z => (lattice_involution_support s z).card) ne'
  have full : lattice_involution_support s x = univ := by
    apply eq_univ_of_forall
    intro i
    rw [lattice_involution_support_mem]
    intro fixed
    obtain ⟨y,hy,_,sub,moved⟩ :=
      unconditional_facet_support_growth h F valid swap x hx i fixed
    have eq := eq_of_subset_of_card_le sub (maximal y hy)
    have mi := (lattice_involution_support_mem s y i).mpr moved
    rw [← eq,lattice_involution_support_mem] at mi
    exact mi fixed
  obtain ⟨C,hc,hxc⟩ := mem_biUnion.mp hx
  obtain ⟨lo,hi⟩ := (valid C hc).2.1 x hxc
  exact ⟨x,full,lo,hi,unconditional_weighted_flag_count h hd F ne valid swap x
    ⟨C,hc,hxc⟩ full r rb rt mono⟩

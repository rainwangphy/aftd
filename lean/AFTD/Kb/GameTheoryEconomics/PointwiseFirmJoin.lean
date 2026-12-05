import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ManyToManyMatching

/-!
# pointwiseFirmJoin

Topic: matching_markets   Node: 2c06b89f40c8

Provenance: formalization of a published result. Source: arXiv:2612.05955 Section 2

The pointwise candidate matching pointwiseFirmJoin R_F μ μ' assigns to each firm f the assignment μ.firm f if R_F f (μ.firm f) (μ'.firm f) holds and μ'.firm f otherwise, and to each worker w the finite set of firms f such that w belongs to firm f's assignment under this candidate.
-/

/-- The pointwise candidate matching sigma for two matchings. -/
noncomputable def pointwiseFirmJoin {F W : Type*} [Fintype F] [DecidableEq F] [DecidableEq W]
    (R_F : F → Finset W → Finset W → Prop)
    (μ μ' : ManyToManyMatching F W) : ManyToManyMatching F W := by
  classical
  exact {
    firm := fun f => if R_F f (μ.firm f) (μ'.firm f) then μ.firm f else μ'.firm f
    worker := fun w => Finset.univ.filter (fun f =>
      w ∈ if R_F f (μ.firm f) (μ'.firm f) then μ.firm f else μ'.firm f)
    mem_firm_iff_mem_worker := by
      intro f w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  }

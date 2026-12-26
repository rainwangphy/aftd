import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.IsAlphaPmmsGoods
import AFTD.Kb.GameTheoryEconomics.IsIdenticallyOrdered
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IdoOrderedPairAllocation
import AFTD.Kb.GameTheoryEconomics.IdoShareBound

/-!
# op_3131_partial_four_fifths_exists

Topic: fair_division   Node: fec9a79851ed

Provenance: formalization of a published result. Source: arXiv:2612.06515, Thm 4.1

For any finite set of goods Fin m, any n ≥ 2 agents with nonnegative additive valuations u that are identically ordered, there exists an allocation σ that is simultaneously EFX and (4/5)-PMMS.
-/

/-- Simultaneous EFX and 4/5-PMMS allocation existence under identical rankings. -/
theorem op_3131_partial_four_fifths_exists :
    ∀ (m n : ℕ) (hn : 2 ≤ n) (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g)
      (h_rank : is_identically_ordered u),
      ∃ σ : Fin m → Fin n, is_efx_goods u σ ∧ is_alpha_pmms_goods (4 / 5) u σ := by
  intro m n hn u hu hr
  obtain ⟨σ,he,hp⟩ := ido_ordered_pair_allocation hn u hu hr
  refine ⟨σ,he,?_⟩
  intro i j hij
  have hd : Disjoint (bundle_of σ i) (bundle_of σ j) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [bundle_of, Finset.mem_filter] at hx hy
    exact hij (hx.2.symm.trans hy.2)
  exact ido_share_bound (u i) (hu i) _ _ hd (he i j hij) (hp i j i)

import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsShareBlocks
import AFTD.Kb.GameTheoryEconomics.MmsSlotsToAllocation
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MmsFiveSixClassPacking
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks

/-!
# subadditive_half_mms_five_six_classes

Topic: fair_division   Node: afb76ce693d4

Provenance: original. Related work: Partial result for OP-4106 in arXiv:2612.31277 §4. Theorem 1 of arXiv:2502.05141 proves half the ordinary maximin share through four agents. Here five agents use a six-part benchmark.

For every natural number m and five real-valued valuations v i on subsets of Fin m, each zero on the empty set, monotone and subadditive, there is a complete allocation σ from Fin m to Fin 5 giving each i value at least (1/2) times maximin_share (v i) 6. The benchmark uses six bundles for each of the five agents.
-/

theorem subadditive_half_mms_five_six_classes (m : ℕ) (v : Fin 5 → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T) :
    ∃ σ : Fin m → Fin 5, ∀ i, (1 / 2 : ℝ) * maximin_share (v i) 6 ≤ v i (bundle_of σ i) := by
  obtain ⟨C,hc⟩ := mms_share_blocks (d := 6) (by decide) v (fun i => (hv i).2.2)
  obtain ⟨σ,hs⟩ := mms_slots_to_allocation (T := fun i : Fin 5 => i) (by decide)
    (mms_five_six_class_packing hc)
  refine ⟨σ, fun i => ?_⟩
  obtain ⟨S,hi,he⟩ := hs i
  exact he.trans ((hv i).2.1.2 _ _ hi)

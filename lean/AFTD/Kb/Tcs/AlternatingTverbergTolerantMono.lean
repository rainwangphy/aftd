import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.IsOrderTypeHomogeneousPullback
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# alternating_tverberg_tolerant_mono

Topic: combinatorics   Node: f4e2b6f0eedf

Provenance: helper lemma. step towards op_4489_tolerance_additivity

If n points guarantee t-tolerant alternating Tverberg partitions in ℝ^d into r sets, then any m ≥ n points also guarantee t-tolerant alternating Tverberg partitions.
-/

set_option maxHeartbeats 1200000

/-- If n points guarantee t-tolerant alternating Tverberg partitions, then any m ≥ n points also guarantee t-tolerant alternating Tverberg partitions. -/
theorem alternating_tverberg_tolerant_mono (d r t n m : ℕ) (hnm : n ≤ m)
    (h : alternating_tverberg_tolerant d r t n) :
    alternating_tverberg_tolerant d r t m := by
  intro p hp Y hY
  let f := Fin.castLEOrderEmb hnm
  let Z := Finset.univ.filter fun j => f j ∈ Y
  have hZ : Z.card ≤ t := by
    apply le_trans _ hY
    exact Finset.card_le_card_of_injOn f (fun _ hj => (Finset.mem_filter.mp hj).2) f.injective.injOn
  obtain ⟨x,hx⟩ := h _ (is_order_type_homogeneous_pullback d m n p hp f) Z hZ
  refine ⟨x, Set.mem_iInter.mpr fun i => ?_⟩
  refine convexHull_mono ?_ (Set.mem_iInter.mp hx i)
  rintro _ ⟨j,⟨hj,hj'⟩, rfl⟩
  exact ⟨f j,⟨hj, fun he => hj' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)⟩,rfl⟩

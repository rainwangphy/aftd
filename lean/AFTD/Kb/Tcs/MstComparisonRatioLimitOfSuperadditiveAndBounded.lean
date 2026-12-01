import AFTD.Prelude
import AFTD.Kb.Tcs.MstMaxComparisonDepth

/-!
# mst_comparison_ratio_limit_of_superadditive_and_bounded

Topic: algorithms   Node: 652bfe0caff8

Provenance: helper lemma. arXiv:2611.40522, Section 1 (Model and Results), Corollary 4 and Theorem 5. OP-2680.

If the maximum MST comparison depth is superadditive in the edge count and its ratios are bounded above, the depth per edge converges to the supremum of the positive-edge ratios.
-/

theorem mst_comparison_ratio_limit_of_superadditive_and_bounded
    (hadd : ∀ a b, mst_max_comparison_depth a + mst_max_comparison_depth b ≤ mst_max_comparison_depth (a+b))
    (hb : BddAbove (Set.range (fun m : ℕ => (mst_max_comparison_depth m : ℝ) / m))) :
    Filter.Tendsto (fun m : ℕ => (mst_max_comparison_depth m : ℝ) / m) Filter.atTop
      (nhds (sSup ((fun m : ℕ => (mst_max_comparison_depth m : ℝ) / m) '' Set.Ici 1))) := by
  let f : ℕ → ℝ := fun m => mst_max_comparison_depth m
  have hs : Subadditive (fun m => -f m) := by
    intro a b
    change -(mst_max_comparison_depth (a+b) : ℝ) ≤ -((mst_max_comparison_depth a : ℕ) : ℝ) + -((mst_max_comparison_depth b : ℕ) : ℝ)
    have h : (mst_max_comparison_depth a : ℝ) + mst_max_comparison_depth b ≤ mst_max_comparison_depth (a+b) := by exact_mod_cast hadd a b
    linarith
  obtain ⟨C, hC⟩ := hb
  have hl : BddBelow (Set.range (fun m : ℕ => -f m / m)) := by
    refine ⟨-C, ?_⟩
    rintro _ ⟨m, rfl⟩
    change -C ≤ -f m / (m : ℝ)
    rw [neg_div]
    exact neg_le_neg (hC (Set.mem_range_self m))
  have H := (hs.tendsto_lim hl).neg
  let S := (fun m : ℕ => f m / m) '' Set.Ici 1
  have eqset : (fun m : ℕ => -f m / m) '' Set.Ici 1 = -S := by
    ext x
    change (∃ m ∈ Set.Ici 1, -f m / m = x) ↔ (∃ m ∈ Set.Ici 1, f m / m = -x)
    constructor <;> rintro ⟨m, hm, h⟩ <;> refine ⟨m, hm, ?_⟩ <;> rw [neg_div] at * <;> linarith
  rw [Subadditive.lim, eqset, Real.sInf_neg, neg_neg] at H
  simpa only [neg_div, neg_neg] using H

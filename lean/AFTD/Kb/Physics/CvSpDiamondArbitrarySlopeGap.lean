import AFTD.Prelude
import AFTD.Kb.Physics.CvSpDiamondDecorationSlopeRecurrence
import AFTD.Kb.Physics.CvSpDiamondDecorationStructure
import AFTD.Kb.Physics.CvDiamondMultiplierBounds
import AFTD.Kb.Physics.CvWindowMultiplierRecurrenceSeparation
import AFTD.Kb.Physics.CvSpSidedDerivativeOrder
import AFTD.Kb.Physics.SpTreeMinPathLen
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.SpTreeMinCutSize
import AFTD.Kb.Physics.CvSpDiamondDecorationTree
import AFTD.Kb.Physics.CvEval
import AFTD.Kb.Physics.CvDiamondTree

/-!
# cv_sp_diamond_arbitrary_slope_gap

Topic: quantum_mechanics   Node: 997553213f5c

Provenance: helper lemma. OP-3076 critical-window asymmetry

For every real r in the open unit interval that is a fixed point of the diamond evaluation, and every natural k, there is a finite binary series-parallel motif H of shortest path and minimum cut at least two, fixed at r, with one-sided derivatives L and R at r satisfying 1<L≤R and L^k<R.
-/

theorem cv_sp_diamond_arbitrary_slope_gap (r : ℝ) (hr : r ∈ Set.Ioo 0 1) (hfix : cv_eval cv_diamond_tree r = r) :
    ∀ k : ℕ, ∃ (H : SeriesParallelTree) (L R : ℝ),
      2 ≤ sp_tree_min_path_len H ∧ 2 ≤ sp_tree_min_cut_size H ∧
      cv_eval H r = r ∧ 1<L ∧ L≤R ∧ HasDerivWithinAt (cv_eval H) L (Set.Iic r) r ∧
      HasDerivWithinAt (cv_eval H) R (Set.Ici r) r ∧ L^k < R := by
  intro k
  obtain ⟨L, R, hL0, hR0, hLrec, hRrec, hderiv⟩ :=
    cv_sp_diamond_decoration_slope_recurrence r hr hfix
  obtain ⟨_hcubic, hA, hB, hbound⟩ := cv_diamond_multiplier_bounds r hr hfix
  have hLgt_all : ∀ j : ℕ, 1 < L j := by
    intro j
    induction j with
    | zero => rw [hL0]; linarith
    | succ m ih =>
      rw [hLrec]
      have hpos : 0 ≤ 2*r^4 * L m := mul_nonneg (le_of_lt hB) (by linarith)
      linarith
  obtain ⟨n, hn⟩ :=
    cv_window_multiplier_recurrence_separation (2*r^2) (2*r^4) L R hA (le_of_lt hB) hbound
      hL0 hR0 hLrec hRrec k
  obtain ⟨hpath, hcut, heval⟩ := cv_sp_diamond_decoration_structure r hfix n
  have hLR : L n ≤ R n :=
    cv_sp_sided_derivative_order (cv_sp_diamond_decoration_tree n) r (L n) (R n) hr
      (hderiv n).1 (hderiv n).2
  exact ⟨cv_sp_diamond_decoration_tree n, L n, R n,
    hpath.ge, by omega, heval, hLgt_all n, hLR, (hderiv n).1, (hderiv n).2, hn⟩

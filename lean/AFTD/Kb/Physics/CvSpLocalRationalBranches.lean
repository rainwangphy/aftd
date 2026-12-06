import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.CvEval
import AFTD.Kb.Physics.CvParallel
import AFTD.Kb.Physics.CvNegativityHierarchicalUniqueTransitionSpMotifs
import AFTD.Kb.PolynomialEventuallyOneSidedSign
import AFTD.Kb.Physics.CvSpRationalBranchOfPolynomialGerm

/-!
# cv_sp_local_rational_branches

Topic: quantum_mechanics   Node: 02772d3e5ea1

Provenance: helper lemma. Local branch structure for the interior critical-window problem OP-3076

For any binary series-parallel tree and any interior input r, on each side of r its evaluation agrees locally with a real rational function whose denominator is positive at r; the rational functions on the two sides may differ.
-/

open Filter in
theorem cv_sp_local_rational_branches (H : SeriesParallelTree) (r : ℝ) (hr : r ∈ Set.Ioo 0 1) :
    (∃ p q : Polynomial ℝ, 0 < q.eval r ∧ ∀ᶠ x in nhdsWithin r (Set.Iic r), cv_eval H x = p.eval x / q.eval x) ∧
    (∃ p q : Polynomial ℝ, 0 < q.eval r ∧ ∀ᶠ x in nhdsWithin r (Set.Ici r), cv_eval H x = p.eval x / q.eval x) := by
  constructor
  · apply cv_sp_rational_branch_of_polynomial_germ H r hr (nhdsWithin r (Set.Iic r)) nhdsWithin_le_nhds (pure_le_nhdsWithin (by simp : r ∈ Set.Iic r))
    intro p
    exact (polynomial_eventually_one_sided_sign p r).1
  · apply cv_sp_rational_branch_of_polynomial_germ H r hr (nhdsWithin r (Set.Ici r)) nhdsWithin_le_nhds (pure_le_nhdsWithin (by simp : r ∈ Set.Ici r))
    intro p
    exact (polynomial_eventually_one_sided_sign p r).2

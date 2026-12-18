import AFTD.Prelude
import AFTD.Kb.Physics.CvSpLeafCounts

/-!
# cv_repeater_min_leaves

Topic: quantum_mechanics   Node: 2827c910dee1

Provenance: formalization of a published result. Source: arXiv:2612.01750

The minimum leaf count M(t,h) over binary series-parallel motifs of height at most h with shortest terminal path and minimum terminal cut both at least two whose homogeneous output is at least t, set to +infinity if no such motif exists.
-/

/-- Minimum leaf count M(t,h) over height-bounded admissible CV series-parallel motifs, taking value top if none exists. -/
noncomputable def cv_repeater_min_leaves (t : ℝ) (h : ℕ) : WithTop ℕ := sInf ((fun n : ℕ => (n : WithTop ℕ)) '' cv_sp_leaf_counts t h)

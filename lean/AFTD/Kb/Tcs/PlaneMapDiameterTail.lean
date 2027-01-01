import AFTD.Prelude
import AFTD.Kb.Tcs.PlaneMapIncidence
import AFTD.Kb.Tcs.IsRootedPlanePair

/-!
# plane_map_diameter_tail

Topic: graphs   Node: fa88008167e6

Provenance: helper lemma. OP-4809, arXiv:2612.48978 §6.1. Each rooted sphere map admits exactly n! edge labelings with variable root label. An automorphism fixing the root and preserving both rotations fixes all labels by transitivity. The constant multiplicity cancels from each probability.

For a multiset d of natural half-degrees and real t, take the real ratio of the number of labels p satisfying is_rooted_plane_pair d p with plane_map_incidence diameter at least t to the total number satisfying is_rooted_plane_pair d. Use zero for a zero denominator.
-/

noncomputable def plane_map_diameter_tail (d : Multiset ℕ) (t : ℝ) : ℝ :=
  (Nat.card {p : PlaneMapLabel d.sum // is_rooted_plane_pair d p ∧
    t ≤ ((plane_map_incidence p.2.1 p.2.2).diam : ℝ)} : ℝ) /
  Nat.card {p : PlaneMapLabel d.sum // is_rooted_plane_pair d p}

import AFTD.Prelude
import AFTD.Kb.Tcs.ClusterEditingHasAsymptoticPair

/-!
# cluster_editing_min_asymptotic_p3_density

Topic: graphs   Node: a98e2522bc54

Provenance: formalization of a published result. Source: arXiv:2612.12043, Section 5, equation (5.4)

For any real number δ, the minimum asymptotic induced P3 density `cluster_editing_min_asymptotic_p3_density δ` is the infimum in ℝ of the set of all real numbers p such that `cluster_editing_has_asymptotic_pair δ p` holds.
-/

/-- The asymptotic minimum induced P3 density f(δ) for a given asymptotic cluster editing distance parameter δ. -/
noncomputable def cluster_editing_min_asymptotic_p3_density (δ : ℝ) : ℝ := sInf {p : ℝ | cluster_editing_has_asymptotic_pair δ p}

import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkCycleTwoRootConcentrationBound
import AFTD.Kb.Tcs.SimpleWalkCycleRootedSplicePositionFormula
import AFTD.Kb.Tcs.SimpleWalkCycleTwoArmGainExceedsRadiusCharge
import AFTD.Kb.Tcs.SimpleWalkCycleMeanHitQuadratic
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.SimpleWalkRootedSpliceGain

/-!
# simple_walk_cycle_two_pendant_arms_strict_splice

Topic: graphs   Node: b752eef6f0fa

Provenance: original. Related work: AFTD fixed-girth unicyclic extremum OP-3056, motivated by arXiv:2611.34295 §3. The classical fixed-girth Kirchhoff-index maximization does not compare the absolute directed asymmetry term. AFTD previously established two-root splicing on certain cliques.

For every cycle of length at least three, two positive pendant paths attached at arbitrary cycle vertices have strictly smaller hitting-time index than a single path of their combined length attached at the longer path’s root. The two roots may coincide.
-/

open SimpleGraph CycleMargin CycleGain

theorem simple_walk_cycle_two_pendant_arms_strict_splice (k a b : ℕ) (r s : Fin (k+3)) (ha : 1≤a) (hab : a≤b) :
    simple_walk_hitting_time_index (tree_attach_pendant_path a (tree_attach_pendant_path b (cycleGraph (k+3)) s) (.inr r)) <
      simple_walk_hitting_time_index (tree_attach_pendant_path (a+b) (cycleGraph (k+3)) s) := by
  have hsep := simple_walk_cycle_two_root_concentration_bound k a b r s ha hab
  have hgain := simple_walk_cycle_two_arm_gain_exceeds_radius_charge (k+3) a b (by omega) ha hab
  rw [← simple_walk_cycle_rooted_splice_position_formula k a b s ha (by omega)] at hgain
  have hrad := mul_le_mul_of_nonneg_left (CycleHit.radius k r s).2
    (by positivity : 0 ≤ (a:ℚ)*b*(3*((k:ℚ)+3)+2*b))
  simp only [simple_walk_rooted_splice_gain,CycleMargin.penalty,Nat.cast_add,Nat.cast_ofNat] at hgain
  try dsimp only at hsep
  linarith only [hsep,hrad,hgain]

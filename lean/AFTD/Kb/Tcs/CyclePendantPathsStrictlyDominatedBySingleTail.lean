import AFTD.Prelude
import AFTD.Kb.Tcs.CycleArmGroupPartitionBalancedOrDominant
import AFTD.Kb.Tcs.CyclePendantPathsRelocationCost
import AFTD.Kb.Tcs.CycleArmPartitionRelocationEnergyBound
import AFTD.Kb.Tcs.CycleCommonRootCompressWithinTwoGroups
import AFTD.Kb.Tcs.CycleTwoGroupSplicePaysGlobalRelocation
import AFTD.Kb.Tcs.SimpleWalkRootedSpliceGain
import AFTD.Kb.Tcs.CycleWithPendantPaths
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex

/-!
# cycle_pendant_paths_strictly_dominated_by_single_tail

Topic: graphs   Node: 67866a410739

Provenance: original. Related work: AFTD fixed-order unicyclic hitting-time-index question OP-3056, following the all-pairs index in arXiv:2611.34295, Section 3.

For a cycle of any circumference at least three carrying any number of positive pendant paths, with at least two paths and arbitrary roots which may coincide, replacing them by one path of the same total length at any cycle vertex strictly increases the all-pairs hitting-time index.
-/

open Finset in
theorem cycle_pendant_paths_strictly_dominated_by_single_tail (g k : ℕ) (hg : 3≤g) (hk : 2≤k)
    (L : Fin k → ℕ) (r : Fin k → Fin g) (hL : ∀ i,0<L i) (o : Fin g) :
    simple_walk_hitting_time_index (cycle_with_pendant_paths g k L r) <
      simple_walk_hitting_time_index (tree_attach_pendant_path (∑ i,L i) (SimpleGraph.cycleGraph g) o) := by
  obtain ⟨I,hI⟩ := cycle_arm_group_partition_balanced_or_dominant k hk L hL
  let a := ∑ i ∈ I,L i
  let b := ∑ i ∈ univ \ I,L i
  have ha : 1≤a := hI.1
  have hab : a≤b := hI.2.1
  have hgroup : b≤2*a ∨ ∃ i, univ \ I={i} := hI.2.2
  have htotal : ∑ i,L i=a+b := by
    dsimp [a,b];rw [add_comm];exact (sum_sdiff (subset_univ I)).symm
  have hcast : (∑ i,(L i:ℚ))=(a:ℚ)+b := by exact_mod_cast htotal
  have hr := cycle_pendant_paths_relocation_cost g k hg L r o
  dsimp only at hr
  rw [hcast] at hr
  have he := cycle_arm_partition_relocation_energy_bound g k hg L r hL I a b rfl rfl ha hab hgroup
  have hc := cycle_common_root_compress_within_two_groups g k hg L hL o I
  change _ ≤ simple_walk_hitting_time_index (tree_attach_pendant_path a
      (tree_attach_pendant_path b (SimpleGraph.cycleGraph g) o) (.inr o)) at hc
  have hs := cycle_two_group_splice_pays_global_relocation g a b hg ha hab o
  dsimp only [simple_walk_rooted_splice_gain] at hs
  dsimp only at he
  rw [htotal];linarith only [hr,he,hc,hs]

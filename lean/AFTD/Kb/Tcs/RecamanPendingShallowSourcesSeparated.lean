import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.RecamanLevelArea
import AFTD.Kb.Tcs.RecamanFloorAreaCharge
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.Tcs.RecamanShallowAreaPartialMatching
import AFTD.Kb.Tcs.RecamanShallowChargeIsLatestWitness
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanExactAreaCharge
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.FiniteWalkDownSteps

/-!
# recaman_pending_shallow_sources_separated

Topic: combinatorics   Node: d69d5bd8fb2a

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§5 and 7. The cumulative height label is from the source.

When two shallow charges have the same departure height and both sources occur by the first target, the area label of the second source exceeds that of the first by at least three.
-/

theorem recaman_level_area_gap_three {N : ℕ} (u : Fin (N+1) → ℤ) (r : ℤ) {a b : Fin N}
    (ab : a < b) (ha : u a.castSucc = r+1) (hb : u b.castSucc = r+1) (up : u a.succ = r+2)
    (floor : ∀ j : Fin (N+1), a.succ ≤ j → j < b.castSucc → r ≤ u j) :
    recaman_level_area u r a.castSucc + 3 ≤ recaman_level_area u r b.castSucc := by
  have le : a.succ ≤ b.castSucc := ab
  have ne : a.succ ≠ b.castSucc := fun h => by rw [h,hb] at up; omega
  have mem : a.succ ∈ Finset.Ico a.succ b.castSucc := Finset.mem_Ico.mpr ⟨le_rfl,lt_of_le_of_ne le ne⟩
  have ub : u a.succ-r ≤ ∑ j ∈ Finset.Ico a.succ b.castSucc, (u j-r) :=
    Finset.single_le_sum (f := fun j => u j-r)
      (fun j hj => sub_nonneg.mpr (floor j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2)) mem
  rw [recaman_level_area_difference u r le, recaman_level_area_step, ha]
  omega

theorem recaman_pending_shallow_sources_separated {N : ℕ} (u : Fin (N+1) → ℤ)
    (hu : finite_walk N u) (a b : Fin N) (ha : a ∈ recaman_shallow_witness_targets u)
    (hb : b ∈ recaman_shallow_witness_targets u) (ab : a < b)
    (sharedLevel : u (recaman_shallow_area_assignment u a).castSucc =
      u (recaman_shallow_area_assignment u b).castSucc)
    (pending : (recaman_shallow_area_assignment u b).castSucc ≤ a.castSucc) :
    let r := u (recaman_shallow_area_assignment u a).castSucc
    recaman_level_area u r (recaman_shallow_area_assignment u a).castSucc+3 ≤
      recaman_level_area u r (recaman_shallow_area_assignment u b).castSucc := by
  classical
  dsimp only
  have A := (recaman_shallow_area_partial_matching u hu).2 a ha
  have B := (recaman_shallow_area_partial_matching u hu).2 b hb
  have ga := recaman_shallow_charge_is_latest_witness u hu a ha
  have gb := recaman_shallow_charge_is_latest_witness u hu b hb
  let r := u (recaman_shallow_area_assignment u a).castSucc
  have la : u a.castSucc=r+1 := ga.1.2.1
  have lb : u b.castSucc=r+1 := by dsimp [r]; rw [sharedLevel]; exact gb.1.2.1
  have hUp := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.1
  have up : u a.succ=r+2 := by omega
  have gap := recaman_level_area_gap_three u r ab la lb up (by
    intro j ij jb
    have := gb.2.2 a.succ j (pending.trans (Fin.castSucc_le_succ _)) ij jb.le
    omega)
  have akey := A.2.2.2.2
  have bkey := B.2.2.2.2
  have x : u a.castSucc-1=r := by omega
  have y : u b.castSucc-1=r := by omega
  rw [x] at akey
  rw [y] at bkey
  change recaman_level_area u r _+3 ≤ recaman_level_area u r _
  omega

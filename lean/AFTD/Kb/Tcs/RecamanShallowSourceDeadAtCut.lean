import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanLevelArea
import AFTD.Kb.Tcs.RecamanFloorAreaCharge
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.Tcs.RecamanShallowChargeIsLatestWitness
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# recaman_shallow_source_dead_at_cut

Topic: combinatorics   Node: 8d4bb7f4ab9a

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§5 and 7. The cumulative height label is from the source.

A descent with no earlier exact witness payment before a cut can never pay a shallow target if the cut ends the walk, repeats its height and area, or reaches two levels higher with at least the original relative area.
-/

theorem recaman_shallow_source_dead_at_cut {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (d : Fin N) (c : Fin (N+1)) (dc : d.castSucc < c)
    (noHit : ∀ t : Fin N, t.castSucc < c → t ∈ finite_walk_witnessed_up_steps u →
      ¬ finite_walk_witness u d.castSucc t)
    (barrier : c.val = N ∨
      (u c = u d.castSucc ∧ recaman_level_area u (u d.castSucc) c =
        recaman_level_area u (u d.castSucc) d.castSucc) ∨
      (u d.castSucc+2 ≤ u c ∧ recaman_level_area u (u d.castSucc) d.castSucc ≤
        recaman_level_area u (u d.castSucc) c)) :
    d ∉ (recaman_shallow_witness_targets u).image (recaman_shallow_area_assignment u) := by
  classical
  intro bad
  obtain ⟨t,ht,eq⟩ := Finset.mem_image.mp bad
  have g := recaman_shallow_charge_is_latest_witness u hu t ht
  dsimp only at g
  rw [eq] at g
  obtain ⟨w,last,depth⟩ := g
  have ct : c ≤ t.castSucc := le_of_not_gt (fun h => noHit t h (Finset.mem_filter.mp ht).1 w)
  let r := u d.castSucc
  have htgt : u t.castSucc = r+1 := w.2.1
  have key : recaman_level_area u r t.castSucc = recaman_level_area u r d.castSucc-1 := by
    rw [recaman_level_area_difference u r w.1.le]
    change recaman_level_area u r d.castSucc + (∑ k ∈ Finset.Ico d.castSucc t.castSucc, (u k-u d.castSucc)) = _
    rw [w.2.2]; omega
  rcases barrier with endval | ⟨lev,atSrc⟩ | ⟨high,atHigh⟩
  · have l := t.isLt
    change c.val ≤ t.val at ct
    omega
  · have lt : c < t.castSucc := lt_of_le_of_ne ct (fun e => by rw [e,htgt] at lev; dsimp [r] at *; omega)
    have area := recaman_level_area_difference u r ct
    have wc : finite_walk_witness u c t := by
      refine ⟨lt,by rw [lev]; exact htgt,?_⟩
      rw [lev]
      change ∑ k ∈ Finset.Ico c t.castSucc, (u k-r) = -1
      change recaman_level_area u r c = recaman_level_area u r d.castSucc at atSrc
      omega
    exact (not_le_of_gt dc) (last _ wc)
  · have nn : 0 ≤ ∑ k ∈ Finset.Ico c t.castSucc, (u k-r) := by
      apply Finset.sum_nonneg
      intro j hj
      have := depth c j dc.le (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2.le
      dsimp [r]
      omega
    have area := recaman_level_area_difference u r ct
    change recaman_level_area u r d.castSucc ≤ recaman_level_area u r c at atHigh
    omega

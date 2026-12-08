import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanFloorAreaCharge
import AFTD.Kb.Tcs.RecamanShallowAreaPartialMatching
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.RecamanLevelArea
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# recaman_shallow_latest_source_descends

Topic: combinatorics   Node: 9eec6cb050a2

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§5 and 7. The cumulative height label is from the source.

The start of every latest shallow witness itself takes a downward step.
-/

theorem recaman_shallow_latest_source_descends {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (s : Fin (N+1)) (t : Fin N) (w : finite_walk_witness u s t)
    (last : ∀ z, finite_walk_witness u z t → z ≤ s)
    (shallow : ∀ i j, s ≤ i → i ≤ j → j ≤ t.castSucc → u i ≤ u j+2) :
    ∃ d : Fin N, d.castSucc = s ∧ u d.succ = u s-1 := by
  obtain ⟨d,sd,dt,hd,down,key⟩ := recaman_shallow_window_area_charge u hu s t w shallow
  have le := (Fin.castSucc_lt_castSucc_iff.mpr dt).le
  have eq := recaman_level_area_difference u (u s) le
  have wd : finite_walk_witness u d.castSucc t := by
    refine ⟨Fin.castSucc_lt_castSucc_iff.mpr dt, ?_, ?_⟩
    · rw [hd]; exact w.2.1
    · rw [hd]; omega
  exact ⟨d,le_antisymm (last _ wd) sd,down⟩

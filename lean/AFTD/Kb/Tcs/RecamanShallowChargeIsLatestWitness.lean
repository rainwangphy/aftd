import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanFloorAreaCharge
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.Tcs.RecamanShallowAreaPartialMatching
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.RecamanExactAreaCharge
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.RecamanLevelArea
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps

/-!
# recaman_shallow_charge_is_latest_witness

Topic: combinatorics   Node: 8ab262f2c42c

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§5 and 7. The cumulative height label is from the source.

A canonical shallow charge is the latest witness itself, and its entire window has drawdown at most two.
-/

theorem recaman_shallow_charge_is_latest_witness {N : ℕ} (u : Fin (N+1) → ℤ)
    (hu : finite_walk N u) (t : Fin N) (ht : t ∈ recaman_shallow_witness_targets u) :
    let d := (recaman_shallow_area_assignment u t).castSucc
    finite_walk_witness u d t ∧
    (∀ s, finite_walk_witness u s t → s ≤ d) ∧
    ∀ i j, d ≤ i → i ≤ j → j ≤ t.castSucc → u i ≤ u j+2 := by
  classical
  have e := (recaman_shallow_area_partial_matching u hu).2 t ht
  obtain ⟨_,s,w,_,depth⟩ := Finset.mem_filter.mp ht
  let d := (recaman_shallow_area_assignment u t).castSucc
  have xy : d < t.castSucc := Fin.castSucc_lt_castSucc_iff.mpr e.2.2.1
  have level : u d = u t.castSucc-1 := e.2.1
  have area := recaman_level_area_difference u (u d) xy.le
  have key := e.2.2.2.2
  rw [← level] at key
  change finite_walk_witness u d t ∧ _
  refine ⟨⟨xy,by omega,by dsimp [d] at *; omega⟩,e.2.2.2.1,?_⟩
  intro i j di ij jt
  exact depth _ _ ((e.2.2.2.1 s w).trans di) ij jt

import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanShallowAreaPartialMatching
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.RecamanExactAreaCharge
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.Tcs.RecamanLevelArea

/-!
# recaman_drawdown_two_witness_descent

Topic: combinatorics   Node: ada385f5ea24

Provenance: original. Related work: OP-2872, https://arxiv.org/html/2612.03291v1, §§5 and 7. The cumulative height label is from the source.

If every forward drop in a finite sign walk is at most two height units, the number of witnessed rises is at most the number of descents.
-/

theorem recaman_drawdown_two_witness_descent {N : ℕ} (u : Fin (N+1) → ℤ)
    (hu : finite_walk N u) (depth : ∀ i j, i ≤ j → u i ≤ u j+2) :
    (finite_walk_witnessed_up_steps u).card ≤ (finite_walk_down_steps u).card := by
  classical
  have eq : recaman_shallow_witness_targets u = finite_walk_witnessed_up_steps u := by
    ext t
    constructor
    · exact fun h => (Finset.mem_filter.mp h).1
    · intro h
      obtain ⟨s,w⟩ := (Finset.mem_filter.mp h).2.2
      let S := Finset.univ.filter (fun s => finite_walk_witness u s t)
      have ne : S.Nonempty := ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,w⟩⟩
      refine Finset.mem_filter.mpr ⟨h, S.max' ne, (Finset.mem_filter.mp (Finset.max'_mem S ne)).2, ?_, ?_⟩
      · intro z hz
        exact Finset.le_max' S z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
      · exact fun _ _ _ le _ => depth _ _ le
  obtain ⟨inj,h⟩ := recaman_shallow_area_partial_matching u hu
  rw [←eq]
  exact Finset.card_le_card_of_injOn _ (fun t ht => (h t ht).1) inj

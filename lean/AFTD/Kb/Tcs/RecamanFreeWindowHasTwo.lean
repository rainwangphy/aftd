import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanDeepFreeWindowDescents
import AFTD.Kb.Tcs.RecamanDeepWindowTwoUnreservedDescents
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps

/-!
# recaman_free_window_has_two

Topic: combinatorics   Node: a63bb432ee14

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §§5, 7 and 9.

In the latest witness interval of each deep witnessed rise, at least two descents have no shallow assignment.
-/

theorem recaman_free_window_has_two {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (t : Fin N) (hit : t∈finite_walk_witnessed_up_steps u) (deep : t∉recaman_shallow_witness_targets u) :
    2≤ (recaman_deep_free_window_descents u t).card := by
  classical
  obtain ⟨s,w⟩ := (Finset.mem_filter.mp hit).2.2
  let Z := Finset.univ.filter (fun i => finite_walk_witness u i t)
  have ne : Z.Nonempty := ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,w⟩⟩
  let k := Z.max' ne
  have w' : finite_walk_witness u k t := (Finset.mem_filter.mp (Finset.max'_mem Z ne)).2
  have last (j) (hj : finite_walk_witness u j t) : j≤ k :=
    Finset.le_max' Z j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  have two := recaman_deep_window_two_unreserved_descents u hu t hit deep k w' last
  apply two.trans (Finset.card_le_card ?_)
  intro d hd
  obtain ⟨fd,kd,dt⟩ := Finset.mem_filter.mp hd
  exact Finset.mem_filter.mpr ⟨fd,dt,fun s sw => (last s sw).trans kd⟩

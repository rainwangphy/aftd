import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteCardLeOfUnequalRisePrefixes
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanDeepSingletonUnreservedBandDescent
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.Tcs.RecamanShallowAreaPartialMatching
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.RecamanSharpPrefixShallowProperty
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanExactAreaCharge
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.RecamanLevelArea
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# recaman_sharp_prefix_shallow_implies_witness_descent

Topic: combinatorics   Node: 1a3b44d7b024

Provenance: original. Related work: OP-2872, https://arxiv.org/html/2612.03291v1, §§5 and 7. The cumulative height label is from the source.

The universal condition that every sharp prefix has only shallow witnessed rises implies the witness–descent bound for every finite walk from zero.
-/

theorem recaman_sharp_prefix_shallow_implies_witness_descent
    (hyp : recaman_sharp_prefix_shallow_property) {N : ℕ} (u : Fin (N+1) → ℤ)
    (h0 : u 0=0) (hu : finite_walk N u) :
    (finite_walk_witnessed_up_steps u).card ≤ (finite_walk_down_steps u).card := by
  classical
  apply finite_card_le_of_unequal_rise_prefixes
  intro t ht eq
  let W := (finite_walk_witnessed_up_steps u).filter (fun i => i<t)
  let D := (finite_walk_down_steps u).filter (fun i => i<t)
  let f := recaman_shallow_area_assignment u
  have sub : W ⊆ recaman_shallow_witness_targets u := hyp N u h0 hu t eq
  obtain ⟨inj,edge⟩ := recaman_shallow_area_partial_matching u hu
  have img : W.image f = D := by
    apply Finset.eq_of_subset_of_card_le
    · intro d hd
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hd
      have e := edge a (sub ha)
      exact Finset.mem_filter.mpr ⟨e.1,e.2.2.1.trans (Finset.mem_filter.mp ha).2⟩
    · rw [Finset.card_image_of_injOn (fun a ha b hb e => inj (sub ha) (sub hb) e)]
      exact eq.ge
  by_cases st : t ∈ recaman_shallow_witness_targets u
  · have e := edge t st
    have fd : f t ∈ D := Finset.mem_filter.mpr ⟨e.1,e.2.2.1⟩
    rw [←img] at fd
    obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp fd
    exact (Finset.mem_filter.mp ha).2.ne (inj (sub ha) st ea)
  · obtain ⟨d,down,free,dt,_⟩ := recaman_deep_singleton_unreserved_band_descent u hu t ht st
    have md : d ∈ D := Finset.mem_filter.mpr ⟨down,dt⟩
    rw [←img] at md
    obtain ⟨a,ha,e⟩ := Finset.mem_image.mp md
    exact free (Finset.mem_image.mpr ⟨a,sub ha,e⟩)

import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.RecamanFallLevelHasUnreservedDescent
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.Tcs.RecamanShallowAreaPartialMatching
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanExactAreaCharge
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.RecamanLevelArea
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# recaman_drawdown_bounds_unreserved_descents

Topic: combinatorics   Node: fa0978957f6d

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§5 and 7. The cumulative height label is from the source.

If the path falls from height p to q later, at least the number of integer levels between q+3 and p inclusive remain outside the canonical shallow charges. This count plus the number of shallow witnessed rises is at most the total descent count.
-/

theorem recaman_drawdown_bounds_unreserved_descents {N : ℕ} (u : Fin (N+1) → ℤ)
    (hu : finite_walk N u) (i j : Fin (N+1)) (ij : i ≤ j) :
    (Finset.Icc (u j+3) (u i)).card + (recaman_shallow_witness_targets u).card ≤
      (finite_walk_down_steps u).card := by
  classical
  let Q := Finset.Icc (u j+3) (u i)
  let U := (recaman_shallow_witness_targets u).image (recaman_shallow_area_assignment u)
  let D := finite_walk_down_steps u
  have rows (q : ℤ) (hq : q ∈ Q) : ∃ d ∈ D \ U, u d.castSucc = q := by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hq
    obtain ⟨d,_,_,lev,down,free⟩ := recaman_fall_level_has_unreserved_descent u hu i j ij q hi lo
    exact ⟨d,Finset.mem_sdiff.mpr ⟨down,free⟩,lev⟩
  have cov : Q ⊆ (D \ U).image (fun d : Fin N => u d.castSucc) := by
    intro q hq
    obtain ⟨d,hd,h⟩ := rows q hq
    exact Finset.mem_image.mpr ⟨d,hd,h⟩
  have cap := (Finset.card_le_card cov).trans Finset.card_image_le
  obtain ⟨inj,edge⟩ := recaman_shallow_area_partial_matching u hu
  have inc : U ⊆ D := by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hd
    exact (edge t ht).1
  have eq : U.card = (recaman_shallow_witness_targets u).card :=
    Finset.card_image_of_injOn inj
  have total := Finset.card_sdiff_add_card_eq_card inc
  change Q.card + (recaman_shallow_witness_targets u).card ≤ D.card
  omega

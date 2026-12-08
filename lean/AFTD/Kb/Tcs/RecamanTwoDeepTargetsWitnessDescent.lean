import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanDeepWindowTwoUnreservedDescents
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanLevelArea
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanExactAreaCharge
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.RecamanShallowAreaPartialMatching
import AFTD.Kb.Tcs.FiniteWalk

/-!
# recaman_two_deep_targets_witness_descent

Topic: combinatorics   Node: 2fb7d11b1bac

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §§5, 7 and 9.

If at most two witnessed rises in a finite walk are deep, the witness count is at most the descent count. If exactly one is deep, the inequality is strict.
-/

theorem recaman_two_deep_targets_witness_descent {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (few : (finite_walk_witnessed_up_steps u \ recaman_shallow_witness_targets u).card ≤ 2) :
    (finite_walk_witnessed_up_steps u).card ≤ (finite_walk_down_steps u).card ∧
    ((finite_walk_witnessed_up_steps u \ recaman_shallow_witness_targets u).card = 1 →
      (finite_walk_witnessed_up_steps u).card < (finite_walk_down_steps u).card) := by
  classical
  let S := recaman_shallow_witness_targets u
  let W := finite_walk_witnessed_up_steps u
  let D := finite_walk_down_steps u
  let I := S.image (recaman_shallow_area_assignment u)
  have ⟨inj,edge⟩ := recaman_shallow_area_partial_matching u hu
  have ds : S⊆W := Finset.filter_subset _ _
  have di : I⊆D := by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hd
    exact (edge t ht).1
  have si : I.card=S.card := Finset.card_image_of_injOn inj
  have ws := Finset.card_sdiff_add_card_eq_card ds
  have dd := Finset.card_sdiff_add_card_eq_card di
  change (W \ S).card≤ 2 at few
  change W.card≤ D.card ∧ ((W \ S).card=1 → W.card< D.card)
  by_cases ne : (W \ S).Nonempty
  · obtain ⟨t,ht⟩ := ne
    obtain ⟨hit,deep⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨s,sw⟩ := (Finset.mem_filter.mp hit).2.2
    let Z := Finset.univ.filter (fun s => finite_walk_witness u s t)
    have has : Z.Nonempty := ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,sw⟩⟩
    let k := Z.max' has
    have wit : finite_walk_witness u k t := (Finset.mem_filter.mp (Finset.max'_mem Z has)).2
    have last (j) (hj : finite_walk_witness u j t) : j≤ k :=
      Finset.le_max' Z j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
    have vac := recaman_deep_window_two_unreserved_descents u hu t hit deep k wit last
    have two : 2≤ (D \ I).card := vac.trans (Finset.card_le_card (Finset.filter_subset _ _))
    constructor <;> omega
  · have empty : (W \ S).card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp ne)
    constructor <;> omega

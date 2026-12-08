import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanFreeDescentCodeProperty
import AFTD.Kb.Tcs.FinitePrefixCodeReservesLastDescent
import AFTD.Kb.Tcs.RecamanShallowAreaPartialMatching
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanLevelArea
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanExactAreaCharge
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalk

/-!
# recaman_free_descent_code_implies_witness_descent

Topic: combinatorics   Node: 943301ba280f

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §§5, 7 and 9.

If a common prefix-free code decodes every deep target from a nonfinal free descent, the witness–descent conjecture holds, with strict inequality on every walk containing a deep target.
-/

theorem recaman_free_descent_code_implies_witness_descent (h : recaman_free_descent_code_property)
    {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) :
    (finite_walk_witnessed_up_steps u).card≤ (finite_walk_down_steps u).card ∧
    ((finite_walk_witnessed_up_steps u \ recaman_shallow_witness_targets u).Nonempty →
      (finite_walk_witnessed_up_steps u).card < (finite_walk_down_steps u).card) := by
  classical
  obtain ⟨C,prefixFree,full⟩ := h
  let S := recaman_shallow_witness_targets u
  let I := S.image (recaman_shallow_area_assignment u)
  let W := finite_walk_witnessed_up_steps u
  let D := finite_walk_down_steps u
  let F := D \ I
  let letter : ℕ → Option Bool := fun j => if h : j< N then
    (if (⟨j,h⟩ : Fin N)∈F then none else some (decide (u (⟨j,h⟩ : Fin N).succ=u (⟨j,h⟩ : Fin N).castSucc+1))) else none
  have covers := full N u hu
  have bounds := finite_prefix_code_reserves_last_descent letter C (W \ S) F prefixFree (by
    intro t ht
    obtain ⟨d,hd,e,he,de,et,_,cd⟩ := covers t ht
    exact ⟨d,hd,e,he,de,et,cd⟩)
  obtain ⟨inj,edges⟩ := recaman_shallow_area_partial_matching u hu
  have ci : I.card=S.card := Finset.card_image_of_injOn inj
  have ids : I⊆D := by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hd
    exact (edges t ht).1
  have sw : S⊆W := Finset.filter_subset _ _
  have sumD := Finset.card_sdiff_add_card_eq_card ids
  have sumW := Finset.card_sdiff_add_card_eq_card sw
  change F.card+I.card=D.card at sumD
  change W.card≤ D.card ∧ ((W \ S).Nonempty → W.card< D.card)
  exact ⟨by omega,fun ne => by have := bounds.2 ne; omega⟩

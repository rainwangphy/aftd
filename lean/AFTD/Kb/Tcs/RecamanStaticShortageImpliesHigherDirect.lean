import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteResourceShortageForcesFree
import AFTD.Kb.Tcs.RecamanHigherStaticShortageProperty
import AFTD.Kb.Tcs.RecamanHigherDirectRepairProperty
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps

/-!
# recaman_static_shortage_implies_higher_direct

Topic: combinatorics   Node: 78d4dd415e21

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §7; matching route for witnessed up-steps.

The static-shortage property implies the higher-owner direct repair property.
-/

theorem recaman_static_shortage_implies_higher_direct (h : recaman_higher_static_shortage_property) : recaman_higher_direct_repair_property := by
  classical
  dsimp [recaman_higher_static_shortage_property] at h
  dsimp [recaman_higher_direct_repair_property]
  intro N u h0 hu t ht f hmatch hinj S htS hsub hclosed hblocked
  let prev := (finite_walk_witnessed_up_steps u).filter (fun i => i < t)
  let eligible := fun (i j : Fin N) =>
    j ∈ finite_walk_down_steps u ∧ j < i ∧
    |u j.castSucc - u i.castSucc| ≤ (1 : ℤ) ∧
    ∀ s : Fin (N+1), finite_walk_witness u s i → s ≤ j.castSucc
  obtain ⟨a,ha,hap,b,hbp,hab,hheight,he,T,hT,hsmall⟩ :=
    h N u h0 hu t ht f hmatch hinj S htS hsub hclosed hblocked
  have hno : f b ∉ T := by
    intro hb
    exact (hT _ hb).2 rfl
  have found : ∃ j ∈ T, ∀ v ∈ prev, f v ≠ j := by
    apply finite_resource_shortage_forces_free prev f eligible b T hno hmatch
    simpa only [prev, eligible] using hsmall
  obtain ⟨j,hj,hfree⟩ := found
  exact ⟨a,ha,hap,b,hbp,hab,hheight,he,j,(hT j hj).1,hfree⟩

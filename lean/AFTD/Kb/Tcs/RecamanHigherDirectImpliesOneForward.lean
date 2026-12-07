import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanHigherDirectRepairProperty
import AFTD.Kb.Tcs.RecamanOneForwardAugmentProperty
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkWitness

/-!
# recaman_higher_direct_implies_one_forward

Topic: combinatorics   Node: c7598ed9a5d9

Provenance: helper lemma. arXiv:2612.03291, Conjecture 7.3

The higher-owner direct repair condition implies the one-forward augmenting condition.
-/

theorem recaman_higher_direct_implies_one_forward (h : recaman_higher_direct_repair_property) : recaman_one_forward_augment_property := by
  dsimp [recaman_one_forward_augment_property]
  intro N u h0 hu t ht f hmatch hinj S₀ S₁ htS₀ hS₀_sub hS₁_sub hS₀_trans hS₁_closed
  let prev := (finite_walk_witnessed_up_steps u).filter (fun i => i < t)
  let eligible := fun (i j : Fin N) =>
    j ∈ finite_walk_down_steps u ∧ j < i ∧
    |u j.castSucc - u i.castSucc| ≤ (1 : ℤ) ∧
    ∀ s : Fin (N+1), finite_walk_witness u s i → s ≤ j.castSucc
  by_cases hcase : ∃ i ∈ S₀, ∃ j, eligible i j ∧ ∀ v ∈ prev, f v ≠ j
  · rcases hcase with ⟨i, hi, j, hel, hfree⟩
    exact ⟨i, Finset.mem_union_left _ hi, j, hel, hfree⟩
  · have hS0_blocked : ∀ i ∈ S₀, ∀ j, eligible i j → ∃ v ∈ prev, f v = j := by
      intro i hi j hel
      by_contra! hnone
      exact hcase ⟨i, hi, j, hel, fun v hv heq => hnone v hv heq⟩
    have hS0_closed : ∀ i ∈ S₀, ∀ v ∈ prev, v < i → eligible i (f v) → v ∈ S₀ := by
      intro i hi v hv hvi helig
      exact (hS₀_trans i hi v hv helig).1 hvi
    obtain ⟨a, haS, haprev, b, hbprev, hab, hheight, hel_ab, j, hel_bj, hfree_bj⟩ :=
      h N u h0 hu t ht f hmatch hinj S₀ htS₀ hS₀_sub hS0_closed hS0_blocked
    have hbS₁ : b ∈ S₁ := (hS₀_trans a haS b hbprev hel_ab).2 hab
    exact ⟨b, Finset.mem_union_right _ hbS₁, j, hel_bj, hfree_bj⟩

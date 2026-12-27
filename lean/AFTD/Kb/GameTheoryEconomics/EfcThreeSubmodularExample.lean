import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ExistsSubmodularInstanceNoEf1EnvyFreeableAllocationWithBobwLottery
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfc
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfcOneIff
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AllocationIsEf1

/-!
# efc_three_submodular_example

Topic: fair_division   Node: fdb2cbe343be

Provenance: helper lemma. OP-4563, refinement of the explicit instance in arXiv:2610.14994, Theorem 5.1. Experiment 81872 checks all 81 allocations, including those with empty bundles. The independent check in experiment 81930 found 24 envy-freeable assignments, only nine of which satisfy EF2.

The three-agent four-good example is normalized, monotone and submodular. For each natural c an EFc and envy-freeable allocation exists exactly when c is at least two. Some envy-freeable allocation is not even EF3.
-/

theorem efc_three_submodular_example :
    let v := fun i S => (ef1_efable_cex_value i S : ℝ)
    (∀ i, v i ∅ = 0) ∧
    (∀ i S T, S ⊆ T → v i S ≤ v i T) ∧
    (∀ i S T, v i (S ∪ T) + v i (S ∩ T) ≤ v i S + v i T) ∧
    (∀ c : ℕ, (∃ A, allocation_is_efc c v A ∧ allocation_is_envy_freeable v A) ↔ 2 ≤ c) ∧
    (∃ A, allocation_is_envy_freeable v A ∧ ¬ allocation_is_efc 3 v A) := by
  let v := fun i S => (ef1_efable_cex_value i S : ℝ)
  have paid (A : Fin 4 → Fin 3) (p : Fin 3 → ℤ)
      (hp : ∀ i, 0 ≤ p i)
      (h : ∀ i j, ef1_efable_cex_value i (allocation_bundle A j) + p j ≤
        ef1_efable_cex_value i (allocation_bundle A i) + p i) :
      allocation_is_envy_freeable v A := by
    refine ⟨fun i => (p i : ℝ), ?_, ?_⟩
    · intro i
      dsimp only; exact_mod_cast hp i
    · intro i j
      dsimp only [v]
      exact_mod_cast h i j
  have monoV (i : Fin 3) (S T : Finset (Fin 4)) (hST : S ⊆ T) : v i S ≤ v i T := by
    dsimp only [v]
    exact_mod_cast ef1_efable_cex_mono i S T hST
  refine ⟨?_, monoV, ?_, ?_, ?_⟩
  · intro i
    have h : ef1_efable_cex_value i ∅ = 0 := by revert i; decide
    simp [h]
  · intro i S T
    dsimp only
    exact_mod_cast ef1_efable_cex_submod i S T
  · intro c
    constructor
    · rintro ⟨A, hA, hfree⟩
      by_contra hc
      have h1 : allocation_is_efc 1 v A := by
        intro i j
        obtain ⟨R,hR,hr,hv⟩ := hA i j
        exact ⟨R,hR,by omega,hv⟩
      have hef := (allocation_is_efc_one_iff v A).mp h1
      rcases ef1_efable_cex_key A with h | ⟨σ, -, hσ⟩
      · exact h ((ef1_efable_cex_ef1_iff A).mp hef)
      · refine ef1_efable_cex_not_envy_freeable_of_perm v A σ ?_ hfree
        dsimp only [v]
        exact_mod_cast hσ
    · intro hc
      refine ⟨![0,0,2,1], ?_, paid ![0,0,2,1] ![0,10,6] (by decide) (by decide)⟩
      intro i j
      have small : ∀ k : Fin 3,
          (allocation_bundle (![0,0,2,1] : Fin 4 → Fin 3) k).card ≤ 2 := by decide
      refine ⟨_, Finset.Subset.refl _, (small j).trans hc, ?_⟩
      rw [Finset.sdiff_self]
      exact monoV i _ _ (Finset.empty_subset _)
  · refine ⟨fun _ => 0, paid (fun _ => 0) ![0,21,21] (by decide) (by decide), ?_⟩
    intro h
    obtain ⟨R, -, hr, hv⟩ := h 1 0
    have pos : ∀ S : Finset (Fin 4), S.card ≤ 3 →
        ef1_efable_cex_value 1 (allocation_bundle (fun _ : Fin 4 => (0 : Fin 3)) 1) <
        ef1_efable_cex_value 1 (allocation_bundle (fun _ : Fin 4 => (0 : Fin 3)) 0 \ S) := by
      decide +kernel
    have contra := pos R hr
    exact (not_lt_of_ge hv) (by dsimp only; exact_mod_cast contra)

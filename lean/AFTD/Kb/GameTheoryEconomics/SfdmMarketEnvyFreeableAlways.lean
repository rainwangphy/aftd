import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# sfdm_market_envy_freeable_always

Topic: fair_division   Node: 57caa4f8deb4

Provenance: helper lemma. arXiv:2612.47109 Sec. 3

For any natural numbers m and n, every complete allocation A : Fin m → Fin n is envy-freeable with respect to a common additive market valuation c : Fin m → ℝ.
-/

/-- Every complete allocation is envy-freeable under a common market valuation. -/
theorem sfdm_market_envy_freeable_always {m n : ℕ}
    (c : Fin m → ℝ) (A : Fin m → Fin n) :
    allocation_is_envy_freeable (fun _ => additive_valuation c) A := by
  rw [allocation_is_envy_freeable]
  let M : ℝ := ∑ j : Fin m, |c j|
  use fun i => M - additive_valuation c (allocation_bundle A i)
  constructor
  · intro i
    have h1 : ∑ j ∈ allocation_bundle A i, c j ≤ ∑ j ∈ allocation_bundle A i, |c j| :=
      Finset.sum_le_sum fun x _ => le_abs_self (c x)
    have h2 : ∑ j ∈ allocation_bundle A i, |c j| ≤ M :=
      Finset.sum_le_univ_sum_of_nonneg (fun x => abs_nonneg (c x))
    change 0 ≤ M - additive_valuation c (allocation_bundle A i)
    dsimp [additive_valuation]
    linarith
  · intro i j
    linarith

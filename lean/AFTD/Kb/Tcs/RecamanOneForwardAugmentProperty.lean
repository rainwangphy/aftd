import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps

/-!
# recaman_one_forward_augment_property

Topic: combinatorics   Node: e4ae84e9b784

Provenance: helper lemma. arXiv:2612.03291, Conjecture 7.3

For each finite sign walk, witnessed target, and valid prior matching of earlier witnesses to shortest-window band-one descents, a strictly backward alternating repair with at most one transition to a later owner reaches an unused eligible descent. The two closed sets encode reachability before and after the forward transition.
-/

noncomputable def recaman_one_forward_augment_property : Prop := by
  classical
  exact (∀ (N : ℕ) (u : Fin (N+1) → ℤ), u 0 = 0 → finite_walk N u →
    ∀ t : Fin N, t ∈ finite_walk_witnessed_up_steps u →
    let prev := (finite_walk_witnessed_up_steps u).filter (fun i => i < t)
    let eligible := fun (i j : Fin N) =>
      j ∈ finite_walk_down_steps u ∧ j < i ∧
      |u j.castSucc - u i.castSucc| ≤ (1 : ℤ) ∧
      ∀ s : Fin (N+1), finite_walk_witness u s i → s ≤ j.castSucc
    ∀ f : Fin N → Fin N,
      (∀ i ∈ prev, eligible i (f i)) → Set.InjOn f (prev : Set (Fin N)) →
      ∀ S₀ S₁ : Finset (Fin N), t ∈ S₀ → S₀ ⊆ insert t prev → S₁ ⊆ prev →
        (∀ i ∈ S₀, ∀ v ∈ prev, eligible i (f v) →
          (v < i → v ∈ S₀) ∧ (i < v → v ∈ S₁)) →
        (∀ i ∈ S₁, ∀ v ∈ prev, v < i → eligible i (f v) → v ∈ S₁) →
        ∃ i ∈ S₀ ∪ S₁, ∃ j, eligible i j ∧ ∀ v ∈ prev, f v ≠ j)

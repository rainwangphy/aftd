import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps

/-!
# recaman_backward_augment_property

Topic: combinatorics   Node: e9a1ce67aa42

Provenance: helper lemma.

For any finite sign walk, any witnessed up-step t, and any valid matching of all earlier witnessed up-steps to eligible shortest-window band-one descents, every backward-closed set containing t has an eligible descent unused by that prior matching. This is the closed-set formulation of a strictly backward-in-time augmenting path.
-/

noncomputable def recaman_backward_augment_property : Prop := by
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
      ∀ S : Finset (Fin N), t ∈ S → S ⊆ insert t prev →
        (∀ i ∈ S, ∀ v ∈ prev, v < i → eligible i (f v) → v ∈ S) →
        ∃ i ∈ S, ∃ j, eligible i j ∧ ∀ v ∈ prev, f v ≠ j)

import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps

/-!
# recaman_strict_upward_direct_exchange_property

Topic: combinatorics   Node: a170c6dfc653

Provenance: helper lemma. arXiv:2612.03291, Conjecture 7.3

Every backward-closed set of blocked witnessed up-steps contains a matched request that can take an earlier descent from a later, strictly higher witness, which in turn can take a free eligible descent.
-/

noncomputable def recaman_strict_upward_direct_exchange_property : Prop := by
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
        (∀ i ∈ S, ∀ j, eligible i j → ∃ v ∈ prev, f v = j) →
        ∃ a ∈ S, a ∈ prev ∧ ∃ b ∈ prev, a < b ∧ u a.castSucc < u b.castSucc ∧
          f b < f a ∧ eligible a (f b) ∧
          ∃ j, eligible b j ∧ ∀ v ∈ prev, f v ≠ j)

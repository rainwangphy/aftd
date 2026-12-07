import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps

/-!
# recaman_higher_private_pair_property

Topic: combinatorics   Node: 861c2f4489cd

Provenance: helper lemma. arXiv:2612.03291, Conjecture 7.3

Every blocked backward-closed matching has a later higher owner with two eligible descents, neither assigned to it, that at most one other earlier witness could use.
-/

noncomputable def recaman_higher_private_pair_property : Prop := by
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
          eligible a (f b) ∧ ∃ x y, x ≠ y ∧ eligible b x ∧ eligible b y ∧
          f b ≠ x ∧ f b ≠ y ∧ ∃ c ∈ prev, ∀ v ∈ prev,
            (eligible v x ∨ eligible v y) → v = b ∨ v = c)

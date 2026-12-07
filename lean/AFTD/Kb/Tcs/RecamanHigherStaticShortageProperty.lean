import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps

/-!
# recaman_higher_static_shortage_property

Topic: combinatorics   Node: 86ecdb1fb55a

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §7; matching route for witnessed up-steps.

Every blocked backward-closed matching of witnessed up-steps has a reachable earlier request whose assigned descent is owned by a later higher request b, together with a finite set of eligible descents for b excluding its assigned descent, with fewer possible other prior owners than descents.
-/

noncomputable def recaman_higher_static_shortage_property : Prop := by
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
          eligible a (f b) ∧ ∃ T : Finset (Fin N),
            (∀ j ∈ T, eligible b j ∧ j ≠ f b) ∧
            ((prev.erase b).filter (fun v => ∃ j ∈ T, eligible v j)).card < T.card)

import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NonreversiblePatrolRadius
import AFTD.Kb.GameTheoryEconomics.ReversiblePatrolRadius

/-!
# not_op_2996_cycle_advantage

Topic: combinatorial_games   Node: b545d84912d2

Provenance: original. Related work: refutes `op_2996_cycle_advantage`

The statement `op_2996_cycle_advantage` is false: Under the current definitions of `reversible_patrol_radius` and `nonreversible_patrol_radius`, both definitions quantify `∃ (p : ℕ → V) (s : ℕ → ℕ), ... ∀ r : ℕ → V, ...`.

Because `p` is an arbitrary walk in `G` and `G.Adj` is symmetric, whenever `p` is a walk and `s` is a reversible schedule (`s (t+1) ∈ {s t, s t + 1, s t - 1}`), the composite walk `p' = p ∘ s` is itself a valid walk in `G`. Pairing `p'` with the trivial non-reversible schedule `s' = id` (which satisfies `s' (t+1) = s' t + 1`) produces the exact same sequence of cop positions: `p' (s' t) = p (s t)` and `p' (s' (t+1)) = p (s (t+1))`.

Therefore, the set of radii `ρ` admitting a winning patrol is identical for the reversible and non-reversible versions on any graph `G`. Taking `sInf`, we have `reversible_patrol_radius G = nonreversible_patrol_radius G` for all graphs `G`. Thus `reversible_patrol_radius G < nonreversible_patrol_radius G` cannot hold for any graph `G`.
-/

theorem not_op_2996_cycle_advantage : ¬ (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      G.Connected ∧ ¬ G.IsTree ∧
      reversible_patrol_radius G < nonreversible_patrol_radius G) := by
  rintro ⟨V, _, _, G, _, _, hlt⟩
  have h_set : {ρ : ℕ |
      ∃ (p : ℕ → V) (s : ℕ → ℕ),
        (∀ (t : ℕ), p (t + 1) = p t ∨ G.Adj (p t) (p (t + 1))) ∧
          (s 0 = 0 ∧ ∀ (t : ℕ), s (t + 1) = s t ∨ s (t + 1) = s t + 1 ∨ s (t + 1) + 1 = s t) ∧
            ∀ (r : ℕ → V),
              (∀ (t : ℕ), r (t + 1) = r t ∨ G.Adj (r t) (r (t + 1))) →
                ∃ t, G.dist (p (s t)) (r t) ≤ ρ ∨ G.dist (p (s (t + 1))) (r t) ≤ ρ}
    =
    {ρ : ℕ |
      ∃ (p : ℕ → V) (s : ℕ → ℕ),
        (∀ (t : ℕ), p (t + 1) = p t ∨ G.Adj (p t) (p (t + 1))) ∧
          (s 0 = 0 ∧ ∀ (t : ℕ), s (t + 1) = s t ∨ s (t + 1) = s t + 1) ∧
            ∀ (r : ℕ → V),
              (∀ (t : ℕ), r (t + 1) = r t ∨ G.Adj (r t) (r (t + 1))) →
                ∃ t, G.dist (p (s t)) (r t) ≤ ρ ∨ G.dist (p (s (t + 1))) (r t) ≤ ρ} := by
    ext ρ
    constructor
    · rintro ⟨p, s, hp, ⟨hs0, hs⟩, hr⟩
      refine ⟨p ∘ s, id, ?_, ?_, ?_⟩
      · intro t
        simp only [Function.comp_apply]
        rcases hs t with h1 | h2 | h3
        · left; rw [h1]
        · rcases hp (s t) with hp1 | hp2
          · left; rw [h2, hp1]
          · right; rw [h2]; exact hp2
        · rcases hp (s (t + 1)) with hp1 | hp2
          · left; rw [← hp1, ← h3]
          · right; rw [← h3]; exact hp2.symm
      · refine ⟨rfl, fun t => Or.inr rfl⟩
      · intro r hr_walk
        obtain ⟨t, ht⟩ := hr r hr_walk
        exact ⟨t, ht⟩
    · rintro ⟨p, s, hp, ⟨hs0, hs⟩, hr⟩
      refine ⟨p, s, hp, ⟨hs0, fun t => ?_⟩, hr⟩
      rcases hs t with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
  have h_eq : reversible_patrol_radius G = nonreversible_patrol_radius G := congrArg sInf h_set
  rw [h_eq] at hlt
  exact lt_irrefl _ hlt

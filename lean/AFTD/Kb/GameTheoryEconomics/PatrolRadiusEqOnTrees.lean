import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NonreversiblePatrolRadius
import AFTD.Kb.GameTheoryEconomics.ReversiblePatrolRadius

/-!
# patrol_radius_eq_on_trees

Topic: combinatorial_games   Node: 60a8708c27e5

Provenance: formalization of a published result. Source: arXiv:2612.04414, Theorem 2

For every finite tree G admitting a winning capture radius for the non-reversible patrolling cop, the reversible patrol capture radius of G is equal to the non-reversible patrol capture radius of G.
-/

/-- Theorem 2 of arXiv:2612.04414: reversibility provides no advantage for deterministic patrol capture radius on trees. -/
theorem patrol_radius_eq_on_trees {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hT : G.IsTree)
    (hnonempty : ∃ ρ : ℕ, ∃ (p : ℕ → V) (s : ℕ → ℕ),
      (∀ t, p (t + 1) = p t ∨ G.Adj (p t) (p (t + 1))) ∧
      (s 0 = 0 ∧ ∀ t, s (t + 1) = s t ∨ s (t + 1) = s t + 1) ∧
      ∀ r : ℕ → V, (∀ t, r (t + 1) = r t ∨ G.Adj (r t) (r (t + 1))) →
        ∃ t, G.dist (p (s t)) (r t) ≤ ρ ∨ G.dist (p (s (t + 1))) (r t) ≤ ρ) :
    reversible_patrol_radius G = nonreversible_patrol_radius G := by
  simp only [reversible_patrol_radius, nonreversible_patrol_radius]
  congr 1
  ext ρ
  constructor
  · rintro ⟨p, s, hp, hs, hc⟩
    -- Unroll the reversible schedule: the cop's actual positions `fun t => p (s t)`
    -- form a walk, patrolled with the strictly increasing schedule `fun t => t`.
    refine ⟨fun t => p (s t), fun t => t, ?_, ⟨rfl, fun t => Or.inr rfl⟩, ?_⟩
    · intro t
      show p (s (t + 1)) = p (s t) ∨ G.Adj (p (s t)) (p (s (t + 1)))
      rcases hs.2 t with h' | h' | h'
      · left; rw [h']
      · rw [h']; exact hp (s t)
      · rw [← h']
        rcases hp (s (t + 1)) with h | h
        · left; exact h.symm
        · right; exact h.symm
    · intro r hr
      obtain ⟨t, ht⟩ := hc r hr
      exact ⟨t, ht⟩
  · rintro ⟨p, s, hp, hs, hc⟩
    exact ⟨p, s, hp,
      ⟨hs.1, fun t => (hs.2 t).elim Or.inl (fun h => Or.inr (Or.inl h))⟩, hc⟩

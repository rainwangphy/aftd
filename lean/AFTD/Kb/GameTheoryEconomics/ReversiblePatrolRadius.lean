import AFTD.Prelude

/-!
# reversible_patrol_radius

Topic: combinatorial_games   Node: 968c8f05fbec

Provenance: formalization of a published result. Source: arXiv:2612.04414, Section 1.3

For a simple graph G on vertices V, reversible_patrol_radius G is defined as the infimum in ℕ of the set of capture radii ρ : ℕ for which there exists a patrol walk p : ℕ → V (where each step p(t+1) equals p(t) or is adjacent to p(t)) and a reversible schedule s : ℕ → ℕ (with s(0) = 0 and s(t+1) ∈ {s(t), s(t)+1, s(t)-1}) such that for every robber walk r : ℕ → V (where each step r(t+1) equals r(t) or is adjacent to r(t)), there exists a time t with G.dist (p (s t)) (r t) ≤ ρ or G.dist (p (s (t + 1))) (r t) ≤ ρ.
-/

/-- The reversible patrol capture radius \tilde{ρ}(G) in the reversible patrolling cop game GameR. -/
noncomputable def reversible_patrol_radius {V : Type*} (G : SimpleGraph V) : ℕ := sInf {ρ : ℕ | ∃ (p : ℕ → V) (s : ℕ → ℕ),
    (∀ t, p (t + 1) = p t ∨ G.Adj (p t) (p (t + 1))) ∧
    (s 0 = 0 ∧ ∀ t, s (t + 1) = s t ∨ s (t + 1) = s t + 1 ∨ s (t + 1) + 1 = s t) ∧
    ∀ r : ℕ → V, (∀ t, r (t + 1) = r t ∨ G.Adj (r t) (r (t + 1))) →
      ∃ t, G.dist (p (s t)) (r t) ≤ ρ ∨ G.dist (p (s (t + 1))) (r t) ≤ ρ}

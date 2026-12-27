import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTransitiveDensity
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.Tcs.Op3412CountViaSupports
import AFTD.Kb.Tcs.Op3412DensityOfCount
import AFTD.Kb.Tcs.AlternatingTransitiveCount

/-!
# op3412_alternating_transitive_limiting_density

Topic: combinatorics   Node: 4f11a0e2e2c9

Provenance: formalization of a published result. Source: arXiv:2612.14000 Sec. 9.3, Question 9.2 (b), A parity identity for tournaments and the inducibility of carousels

For every integer m ≥ 1 and every real ε > 0, there exists a threshold N such that for every n ≥ N, every tournament T on Fin n and 2-colouring c : Fin n → Bool has alternating transitive m-set density at most 2^{1-m} + ε.
-/

/-- OP-3412: Question 9.2 (b) of arXiv:2612.14000: the maximum limiting density of alternating transitive m-sets in 2-coloured tournaments is 2^{1-m}. -/
theorem op3412_alternating_transitive_limiting_density :
    ∀ (m : ℕ), m ≥ 1 → ∀ (ε : ℝ), ε > 0 →
      ∃ (N : ℕ), ∀ (n : ℕ), n ≥ N →
        ∀ (T : Digraph (Fin n)) (hT : digraph_is_tournament T) (c : Fin n → Bool),
          alternating_transitive_density T c m ≤ (2 : ℝ) ^ (1 - (m : ℤ)) + ε := by
  intro m hm ε he
  obtain ⟨N,hN⟩ := op3412_density_of_count m hm ε he
  exact ⟨N,fun n hn T ht c => hN n hn T c (op3412_count_via_supports hm T ht c)⟩

import AFTD.Prelude
import AFTD.Kb.Tcs.Op3412DensityOfCount
import AFTD.Kb.Tcs.Op3412CountMonoTransitive
import AFTD.Kb.Tcs.AlternatingTransitiveDensity
import AFTD.Kb.Tcs.AlternatingTransitiveCount
import AFTD.Kb.Tcs.DigraphIsTournament

/-!
# op3412_density_mono_transitive

Topic: combinatorics   Node: bf57dde90b26

Provenance: helper lemma. Auxiliary result for OP-3412, arXiv:2612.14000, Question 9.2(b).

For every positive integer m and every positive real ε there is N such that for every n at least N, every tournament T on Fin n, every Bool-colouring c and every natural-valued vertex rank strictly increasing on same-colour arcs, the density of alternating transitive m-sets is at most 2^(1−m) + ε.
-/

theorem op3412_density_mono_transitive (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (T : Digraph (Fin n)), digraph_is_tournament T →
    ∀ (c : Fin n → Bool) (r : Fin n → ℕ), (∀ x y, c x = c y → T.Adj x y → r x < r y) →
      alternating_transitive_density T c m ≤ (2 : ℝ) ^ (1 - (m : ℤ)) + ε := by
  obtain ⟨N,hN⟩ := op3412_density_of_count m hm ε he
  exact ⟨N, fun n hn T ht c r hr => hN n hn T c (op3412_count_mono_transitive m hm T ht c r hr)⟩

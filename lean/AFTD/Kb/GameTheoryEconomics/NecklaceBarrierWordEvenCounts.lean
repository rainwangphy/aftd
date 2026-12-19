import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NecklaceBarrierWord

/-!
# necklace_barrier_word_even_counts

Topic: fair_division   Node: c9d320d0355e

Provenance: helper lemma. arXiv:2612.09956, Section 4.3

For all natural numbers $r$, $q$, and $t$, if $r$ is even, $q$ is odd, and $t \ge 2$, then the counts of `false` and `true` in `necklace_barrier_word r q t` are both even.
-/

/-- For even r and odd q, each color in N(r, q, t) appears an even number of times. -/
theorem necklace_barrier_word_even_counts (r q t : ℕ) (hr : Even r) (hq : Odd q) (ht : 2 ≤ t) :
    Even ((necklace_barrier_word r q t).count false) ∧ Even ((necklace_barrier_word r q t).count true) := by
  have h_false : (necklace_barrier_word r q t).count false = t + (t - 2) + r * (t + 1) := by
    dsimp [necklace_barrier_word]
    simp [List.count_flatten, List.count_replicate]
    omega
  have h_true : (necklace_barrier_word r q t).count true = 1 + q + r * q := by
    dsimp [necklace_barrier_word]
    simp [List.count_flatten, List.count_replicate]
    omega
  rw [h_false, h_true]
  constructor
  · rcases hr with ⟨k, rfl⟩
    use (t - 1 + k * (t + 1))
    have : (k + k) * (t + 1) = 2 * (k * (t + 1)) := by ring
    omega
  · rcases hr with ⟨k, rfl⟩
    rcases hq with ⟨m, rfl⟩
    use (1 + m + k * (2 * m + 1))
    have : (k + k) * (2 * m + 1) = 2 * (k * (2 * m + 1)) := by ring
    omega

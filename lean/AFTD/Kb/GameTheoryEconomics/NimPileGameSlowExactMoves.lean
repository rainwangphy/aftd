import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NimPileGame
import AFTD.Kb.GameTheoryEconomics.SlowExactNimFollowers
import AFTD.Kb.GameTheoryEconomics.SlowExactNimStep
import AFTD.Kb.GameTheoryEconomics.ImpartialGame

/-!
# nim_pile_game_slow_exact_moves

Topic: combinatorial_games   Node: 92cf9b60aab9

Provenance: helper lemma. arXiv:2612.25516 Table 1, step for Corollary 7.1

For positive k the slow exact rule gives precisely the existing slow exact k-Nim followers.
-/

theorem nim_pile_game_slow_exact_moves (n k : ℕ) (hk : 1 ≤ k) (x y : Fin n → ℕ) :
    (nim_pile_game n k true true).moves x y ↔ y ∈ slow_exact_nim_followers k n x := by
  simp only [nim_pile_game, if_true, true_implies, slow_exact_nim_followers,
    Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨hle, _, hcard, hstep⟩
    refine ⟨Finset.univ.filter (fun i => y i < x i), ⟨hcard, ?_⟩, ?_⟩
    · intro i hi
      exact Nat.zero_lt_of_lt (Finset.mem_filter.mp hi).2
    · funext i
      simp only [slow_exact_nim_step, Finset.mem_filter, Finset.mem_univ, true_and]
      specialize hle i
      specialize hstep i
      split <;> omega
  · rintro ⟨s, ⟨hc, hp⟩, rfl⟩
    have he : Finset.univ.filter (fun i => slow_exact_nim_step x s i < x i) = s := by
      ext i
      rw [Finset.mem_filter]
      by_cases hi : i ∈ s
      · simp [slow_exact_nim_step, hi, Nat.sub_lt (hp i hi) Nat.one_pos]
      · simp [slow_exact_nim_step, hi]
    rw [he, hc]
    refine ⟨?_, hk, rfl, ?_⟩ <;> intro i <;> unfold slow_exact_nim_step <;> split <;> omega

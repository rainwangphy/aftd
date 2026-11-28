import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PlackettLuceEntropy
import AFTD.Kb.GameTheoryEconomics.PlackettLuceEntropyEq
import AFTD.Kb.GameTheoryEconomics.PlackettLuceEntropyGeWinnerEntropy

/-!
# plackett_luce_ranking_entropy_ge_winner_entropy

Topic: social_choice   Node: e92214feeaf6

Provenance: helper lemma. Preference Elicitation as Average-Case Sorting (AAAI 2021)

For any n ≥ 1 and any strictly positive probability vector p on {0, ..., n-1}, the Plackett-Luce ranking entropy is at least the winner entropy ∑_{i=0}^{n-1} -p_i * log(p_i).
-/

/-- The Plackett-Luce ranking entropy on n alternatives is at least its winner entropy. -/
theorem plackett_luce_ranking_entropy_ge_winner_entropy
    (n : ℕ) (hn : 1 ≤ n) (p : ℕ → ℝ)
    (hp_pos : ∀ i ∈ Finset.range n, 0 < p i)
    (hp_sum : ∑ i ∈ Finset.range n, p i = 1) :
    ∑ i ∈ Finset.range n, Real.negMulLog (p i) ≤ plackett_luce_entropy p (Finset.range n) := by
  have hS : (Finset.range n).Nonempty := by
    rw [Finset.nonempty_range_iff]
    omega
  have h_eq := plackett_luce_entropy_eq p (Finset.range n) hS hp_pos
  rw [hp_sum] at h_eq
  have h_div : ∀ a ∈ Finset.range n, p a / 1 = p a := fun a _ => div_one (p a)
  have h_first : ∑ a ∈ Finset.range n, Real.negMulLog (p a / 1) = ∑ a ∈ Finset.range n, Real.negMulLog (p a) :=
    Finset.sum_congr rfl fun a ha => by rw [h_div a ha]
  rw [h_first] at h_eq
  have h_second_nonneg : 0 ≤ ∑ a ∈ Finset.range n, p a / 1 * plackett_luce_entropy p ((Finset.range n).erase a) := by
    refine Finset.sum_nonneg fun a ha => ?_
    rw [h_div a ha]
    have hpa : 0 ≤ p a := le_of_lt (hp_pos a ha)
    have hrem : 0 ≤ plackett_luce_entropy p ((Finset.range n).erase a) := by
      refine plackett_luce_entropy_ge_winner_entropy_nonneg p ((Finset.range n).erase a) fun b hb => ?_
      exact hp_pos b (Finset.mem_of_mem_erase hb)
    exact mul_nonneg hpa hrem
  linarith

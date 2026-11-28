import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PlackettLuceEntropy
import AFTD.Kb.GameTheoryEconomics.RankingsOfEqBiUnion
import AFTD.Kb.GameTheoryEconomics.RankingsOf
import AFTD.Kb.GameTheoryEconomics.RankingsOfEmpty
import AFTD.Kb.GameTheoryEconomics.PlackettLuceEntropyEq
import AFTD.Kb.GameTheoryEconomics.PlackettLuceProb

/-!
# plackett_luce_two_items_ranking_entropy_eq_winner_entropy

Topic: social_choice   Node: b934d6192c2b

Provenance: helper lemma. Preference Elicitation as Average-Case Sorting (AAAI 2021)

For any a ∈ (0, 1), the Plackett-Luce ranking entropy on two alternatives {0, 1} with weights a and 1 - a is equal to the winner entropy -a * log(a) - (1 - a) * log(1 - a).
-/

open Finset in
lemma plackett_luce_two_items_ranking_entropy_eq_winner_entropy_prob_singleton (w : ℕ → ℝ) (b : ℕ) (hb : w b ≠ 0) :
    plackett_luce_prob w [b] = 1 := by
  dsimp [plackett_luce_prob]
  simp [hb]

open Finset in
lemma plackett_luce_two_items_ranking_entropy_eq_winner_entropy_rankings_singleton (b : ℕ) :
    rankings_of {b} = {[b]} := by
  have hS : ({b} : Finset ℕ).Nonempty := singleton_nonempty b
  rw [rankings_of_eq_biUnion {b} hS]
  simp [rankings_of_empty]

open Finset in
lemma plackett_luce_two_items_ranking_entropy_eq_winner_entropy_entropy_singleton (w : ℕ → ℝ) (b : ℕ) (hb : w b ≠ 0) :
    plackett_luce_entropy w {b} = 0 := by
  dsimp [plackett_luce_entropy]
  rw [plackett_luce_two_items_ranking_entropy_eq_winner_entropy_rankings_singleton b]
  simp [plackett_luce_two_items_ranking_entropy_eq_winner_entropy_prob_singleton w b hb]

/-- On two alternatives, the Plackett-Luce ranking entropy equals the binary winner entropy. -/
theorem plackett_luce_two_items_ranking_entropy_eq_winner_entropy
    (a : ℝ) (ha_pos : 0 < a) (ha_lt : a < 1) :
    plackett_luce_entropy (fun i => if i = 0 then a else 1 - a) (Finset.range 2) =
      Real.negMulLog a + Real.negMulLog (1 - a) := by
  open Finset in
  let w : ℕ → ℝ := fun i => if i = 0 then a else 1 - a
  have hw0 : w 0 = a := if_pos rfl
  have hw1 : w 1 = 1 - a := if_neg (by decide)
  have hw0_pos : 0 < w 0 := by rw [hw0]; exact ha_pos
  have hw1_pos : 0 < w 1 := by rw [hw1]; linarith
  have hw_pos : ∀ b ∈ Finset.range 2, 0 < w b := by
    intro b hb
    simp only [Finset.mem_range] at hb
    interval_cases b
    · exact hw0_pos
    · exact hw1_pos
  have hS : (Finset.range 2 : Finset ℕ).Nonempty := by
    rw [Finset.nonempty_range_iff]
    omega
  have h_range : (Finset.range 2 : Finset ℕ) = {0, 1} := by decide
  have h_sum : ∑ b ∈ Finset.range 2, w b = 1 := by
    rw [h_range, Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp [w]
    ring
  rw [plackett_luce_entropy_eq w (Finset.range 2) hS hw_pos]
  rw [h_sum]
  have h_erase0 : ({0, 1} : Finset ℕ).erase 0 = {1} := by decide
  have h_erase1 : ({0, 1} : Finset ℕ).erase 1 = {0} := by decide
  have h_ent1 : plackett_luce_entropy w (({0, 1} : Finset ℕ).erase 0) = 0 := by
    rw [h_erase0]
    exact plackett_luce_two_items_ranking_entropy_eq_winner_entropy_entropy_singleton w 1 (ne_of_gt hw1_pos)
  have h_ent0 : plackett_luce_entropy w (({0, 1} : Finset ℕ).erase 1) = 0 := by
    rw [h_erase1]
    exact plackett_luce_two_items_ranking_entropy_eq_winner_entropy_entropy_singleton w 0 (ne_of_gt hw0_pos)
  have h_term2 : ∑ a ∈ Finset.range 2, w a / 1 * plackett_luce_entropy w ((Finset.range 2).erase a) = 0 := by
    rw [h_range, Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [h_ent1, h_ent0]
    ring
  have h_term1 : ∑ a_1 ∈ Finset.range 2, Real.negMulLog (w a_1 / 1) = Real.negMulLog a + Real.negMulLog (1 - a) := by
    rw [h_range, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [div_one]
    rw [hw0, hw1]
  rw [h_term1, h_term2, add_zero]

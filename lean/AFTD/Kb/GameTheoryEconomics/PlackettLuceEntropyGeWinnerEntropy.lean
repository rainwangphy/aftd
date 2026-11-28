import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PlackettLuceEntropy
import AFTD.Kb.GameTheoryEconomics.PlackettLuceEntropyEq
import AFTD.Kb.GameTheoryEconomics.RankingsOf
import AFTD.Kb.GameTheoryEconomics.SumPlackettLuceProb
import AFTD.Kb.GameTheoryEconomics.PlackettLuceProb
import AFTD.Kb.GameTheoryEconomics.MemRankingsOfIff

/-!
# plackett_luce_entropy_ge_winner_entropy

Topic: social_choice   Node: 378bf99c6c8f

Provenance: original. Related work: knowledgebase

For any n ≥ 2 and any strictly positive probability vector p on {0, ..., n-1}, the Plackett-Luce ranking entropy on {0, ..., n-1} is at least the winner entropy ∑_{i=0}^{n-1} -p_i log p_i.
-/

lemma plackett_luce_entropy_ge_winner_entropy_prob_nonneg (w : ℕ → ℝ) (l : List ℕ) (hw : ∀ x ∈ l, 0 ≤ w x) :
    0 ≤ plackett_luce_prob w l := by
  induction l with
  | nil =>
    simp [plackett_luce_prob]
  | cons a t ih =>
    have ha : 0 ≤ w a := hw a List.mem_cons_self
    have ht : ∀ x ∈ t, 0 ≤ w x := fun x hx => hw x (List.mem_cons_of_mem a hx)
    have iht := ih ht
    simp only [plackett_luce_prob]
    have hsum : 0 ≤ (t.map w).sum := by
      refine List.sum_nonneg ?_
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact ht y hy
    by_cases h0 : w a + (t.map w).sum = 0
    · rw [h0, div_zero, zero_mul]
    · have hdenom : 0 < w a + (t.map w).sum := by
        rcases lt_or_eq_of_le (add_nonneg ha hsum) with h | h
        · exact h
        · exact False.elim (h0 h.symm)
      exact mul_nonneg (div_nonneg ha (le_of_lt hdenom)) iht

lemma plackett_luce_entropy_ge_winner_entropy_nonneg (w : ℕ → ℝ) (S : Finset ℕ) (hw : ∀ b ∈ S, 0 < w b) :
    0 ≤ plackett_luce_entropy w S := by
  unfold plackett_luce_entropy
  refine Finset.sum_nonneg fun l hl => ?_
  have h_mem : ∀ x ∈ l, 0 ≤ w x := by
    intro x hx
    rw [mem_rankings_of_iff] at hl
    have : x ∈ S := by
      rw [← hl.2, List.mem_toFinset]
      exact hx
    exact le_of_lt (hw x this)
  have h0 : 0 ≤ plackett_luce_prob w l := plackett_luce_entropy_ge_winner_entropy_prob_nonneg w l h_mem
  have h1 : plackett_luce_prob w l ≤ 1 := by
    have hsum := sum_plackett_luce_prob w S.card S rfl hw
    rw [← hsum]
    refine Finset.single_le_sum (fun t ht => ?_) hl
    rw [mem_rankings_of_iff] at ht
    have ht_mem : ∀ x ∈ t, 0 ≤ w x := by
      intro x hx
      have : x ∈ S := by
        rw [← ht.2, List.mem_toFinset]
        exact hx
      exact le_of_lt (hw x this)
    exact plackett_luce_entropy_ge_winner_entropy_prob_nonneg w t ht_mem
  exact Real.negMulLog_nonneg h0 h1

/-- For any probability vector p on n ≥ 2 items, the Plackett-Luce ranking entropy is at least the winner entropy. -/
theorem plackett_luce_entropy_ge_winner_entropy (n : ℕ) (hn : 2 ≤ n) (p : ℕ → ℝ)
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

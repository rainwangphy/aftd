import AFTD.Prelude

/-!
# op_3982_partial_lead_zero_of_lt

Topic: combinatorics   Node: 0732bf685d54

Provenance: helper lemma. arXiv:2612.29309 Sec. 1.1

For any finite alphabet α with decidable equality, letter probability distribution p : α → ℝ (with ∀ a, 0 ≤ p a and ∑ a, p a = 1), words A and B of length ℓ, and any string length n < ℓ, the score lead Δ(n) = P(N_B > N_A) - P(N_A > N_B) is zero.
-/

/-- The score lead is zero at all lengths strictly less than the word length. -/
theorem op_3982_partial_lead_zero_of_lt {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (hp_nonneg : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1)
    {ℓ n : ℕ} (hlt : n < ℓ) (A B : Fin ℓ → α) :
    let word_count (X : Fin ℓ → α) (w : Fin n → α) : ℕ :=
      ((Finset.range (n + 1 - ℓ)).filter (fun i =>
        if h : i + ℓ ≤ n then ∀ j : Fin ℓ, w ⟨i + j.val, by omega⟩ = X j
        else False)).card
    let win_prob (X Y : Fin ℓ → α) : ℝ :=
      ∑ w : Fin n → α, if word_count Y w < word_count X w then (∏ i : Fin n, p (w i)) else 0
    win_prob B A - win_prob A B = 0 := by
  dsimp only
  have hsub : n + 1 - ℓ = 0 := by omega
  simp [hsub]

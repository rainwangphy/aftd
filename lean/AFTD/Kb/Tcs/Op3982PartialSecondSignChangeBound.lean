import AFTD.Prelude
import AFTD.Kb.Tcs.Op3982PartialSignChangeGeLength
import AFTD.Kb.Tcs.IsSignChange

/-!
# op_3982_partial_second_sign_change_bound

Topic: combinatorics   Node: 9ae2caa87a69

Provenance: helper lemma. arXiv:2612.29309 Sec. 12, open question 2

Let α be a finite type with decidable equality, p : α → ℝ a probability distribution (with ∀ a, 0 ≤ p a and ∑ a, p a = 1), ℓ a natural number, and A, B : Fin ℓ → α two words of length ℓ. If (n₁, n₂) and (n₃, n₄) are two sign changes of the score lead sequence Δ(n) = P(N_B > N_A) - P(N_A > N_B) satisfying is_sign_change with n₂ ≤ n₃, then ℓ + 2 ≤ n₄.
-/

/-- If an asymmetric word counting game has two successive sign changes (n₁, n₂) and (n₃, n₄) with n₂ ≤ n₃, then ℓ + 2 ≤ n₄. -/
theorem op_3982_partial_second_sign_change_bound {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (hp_nonneg : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1)
    {ℓ : ℕ} (A B : Fin ℓ → α) (n₁ n₂ n₃ n₄ : ℕ)
    (hsc1 :
      let word_count {n : ℕ} (X : Fin ℓ → α) (w : Fin n → α) : ℕ :=
        ((Finset.range (n + 1 - ℓ)).filter (fun i =>
          if h : i + ℓ ≤ n then ∀ j : Fin ℓ, w ⟨i + j.val, by omega⟩ = X j
          else False)).card
      let win_prob (n : ℕ) (X Y : Fin ℓ → α) : ℝ :=
        ∑ w : Fin n → α, if word_count Y w < word_count X w then (∏ i : Fin n, p (w i)) else 0
      let lead (n : ℕ) : ℝ := win_prob n B A - win_prob n A B
      is_sign_change lead n₁ n₂)
    (hsc2 :
      let word_count {n : ℕ} (X : Fin ℓ → α) (w : Fin n → α) : ℕ :=
        ((Finset.range (n + 1 - ℓ)).filter (fun i =>
          if h : i + ℓ ≤ n then ∀ j : Fin ℓ, w ⟨i + j.val, by omega⟩ = X j
          else False)).card
      let win_prob (n : ℕ) (X Y : Fin ℓ → α) : ℝ :=
        ∑ w : Fin n → α, if word_count Y w < word_count X w then (∏ i : Fin n, p (w i)) else 0
      let lead (n : ℕ) : ℝ := win_prob n B A - win_prob n A B
      is_sign_change lead n₃ n₄)
    (hle : n₂ ≤ n₃) :
    ℓ + 2 ≤ n₄ := by
  have h_le_n1 : ℓ ≤ n₁ := op_3982_partial_sign_change_ge_length p hp_nonneg hp_sum A B n₁ n₂ hsc1
  have h1 : n₁ < n₂ := hsc1.1
  have h2 : n₃ < n₄ := hsc2.1
  omega

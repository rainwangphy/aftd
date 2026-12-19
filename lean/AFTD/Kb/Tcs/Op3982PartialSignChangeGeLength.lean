import AFTD.Prelude
import AFTD.Kb.Tcs.IsSignChange

/-!
# op_3982_partial_sign_change_ge_length

Topic: combinatorics   Node: 40e1f01eefb2

Provenance: helper lemma. arXiv:2612.29309 Sec. 1.1

Let α be a finite type with decidable equality, p : α → ℝ a probability distribution (with ∀ a, 0 ≤ p a and ∑ a, p a = 1), ℓ a natural number, and A, B : Fin ℓ → α two words of length ℓ. If (n₁, n₂) is a sign change of the score lead sequence Δ(n) = P(N_B > N_A) - P(N_A > N_B) for overlapping word counts under the product measure of p (satisfying n₁ < n₂, Δ(n₁) * Δ(n₂) < 0, and Δ(m) = 0 for all n₁ < m < n₂), then ℓ ≤ n₁.
-/

/-- Any sign change of the score lead sequence must occur at or after the word length. -/
theorem op_3982_partial_sign_change_ge_length {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (hp_nonneg : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1)
    {ℓ : ℕ} (A B : Fin ℓ → α) (n₁ n₂ : ℕ)
    (hsc :
      let word_count {n : ℕ} (X : Fin ℓ → α) (w : Fin n → α) : ℕ :=
        ((Finset.range (n + 1 - ℓ)).filter (fun i =>
          if h : i + ℓ ≤ n then ∀ j : Fin ℓ, w ⟨i + j.val, by omega⟩ = X j
          else False)).card
      let win_prob (n : ℕ) (X Y : Fin ℓ → α) : ℝ :=
        ∑ w : Fin n → α, if word_count Y w < word_count X w then (∏ i : Fin n, p (w i)) else 0
      let lead (n : ℕ) : ℝ := win_prob n B A - win_prob n A B
      is_sign_change lead n₁ n₂) :
    ℓ ≤ n₁ := by
  dsimp only [is_sign_change] at hsc
  by_contra hnot
  have hn1 : n₁ < ℓ := Nat.lt_of_not_le hnot
  have hzero : ∀ {n : ℕ}, n < ℓ → ∀ (X : Fin ℓ → α) (w : Fin n → α),
      ((Finset.range (n + 1 - ℓ)).filter (fun i =>
        if h : i + ℓ ≤ n then ∀ j : Fin ℓ, w ⟨i + j.val, by omega⟩ = X j
        else False)).card = 0 := by
    intro n hn X w
    have hsub : n + 1 - ℓ = 0 := by omega
    simp [hsub]
  have hwin : ∀ X Y : Fin ℓ → α,
      (∑ w : Fin n₁ → α,
        if ((Finset.range (n₁ + 1 - ℓ)).filter (fun i =>
              if h : i + ℓ ≤ n₁ then ∀ j : Fin ℓ, w ⟨i + j.val, by omega⟩ = Y j
              else False)).card <
           ((Finset.range (n₁ + 1 - ℓ)).filter (fun i =>
              if h : i + ℓ ≤ n₁ then ∀ j : Fin ℓ, w ⟨i + j.val, by omega⟩ = X j
              else False)).card
        then (∏ i : Fin n₁, p (w i)) else 0) = 0 := by
    intro X Y
    apply Finset.sum_eq_zero
    intro w hw
    rw [hzero hn1 Y w, hzero hn1 X w]
    simp
  have hprod := hsc.2.1
  rw [hwin B A, hwin A B] at hprod
  norm_num at hprod

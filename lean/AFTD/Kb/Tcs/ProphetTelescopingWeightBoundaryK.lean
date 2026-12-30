import AFTD.Prelude

/-!
# prophet_telescoping_weight_boundary_k

Topic: online_algorithms   Node: 48a38360c6c2

Provenance: helper lemma. arXiv:2612.41760 Lemma 2.2

For all natural numbers n and k satisfying 2 ≤ n and k < n, let r = 1 - 1/n in ℝ and let β : ℕ → ℝ be defined by β(i) = (1/n) * r^(n - i); then ((n : ℝ) - 1) * β(k + 1) = r^(n - k), where n - i and n - k denote subtraction in ℕ.
-/

/-- Boundary weight at k + 1: ((n : ℝ) - 1) * β(k + 1) = r^(n - k). -/
theorem prophet_telescoping_weight_boundary_k (n k : ℕ) (hn : 2 ≤ n) (hk : k < n) :
    let r : ℝ := 1 - 1 / (n : ℝ)
    let β : ℕ → ℝ := fun i => (1 / (n : ℝ)) * r ^ (n - i)
    ((n : ℝ) - 1) * β (k + 1) = r ^ (n - k) := by
  intro r β
  have hn_ne : (n : ℝ) ≠ 0 := by
    have : 2 ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hr : ((n : ℝ) - 1) * (1 / (n : ℝ)) = r := by
    dsimp [r]
    field_simp
  have hpow : n - k = (n - (k + 1)) + 1 := by omega
  change ((n : ℝ) - 1) * ((1 / (n : ℝ)) * r ^ (n - (k + 1))) = r ^ (n - k)
  rw [← mul_assoc, hr]
  rw [hpow, pow_succ' r (n - (k + 1))]

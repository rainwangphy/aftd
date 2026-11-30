import AFTD.Prelude

/-!
# injective_transcript_card_le

Topic: distributed   Node: e2197068decd

Provenance: helper lemma. arXiv:2611.37489 Section 6.1

If B >= 1 and there is an injective map from binary strings of k blocks of size B to c blocks of size B, then k <= c.
-/

/-- Injectivity from (Fin k -> Fin B -> Bool) to (Fin c -> Fin B -> Bool) implies k <= c when B >= 1. -/
theorem injective_transcript_card_le {k c B : ℕ} (hB : 1 ≤ B)
    (f : (Fin k → Fin B → Bool) → (Fin c → Fin B → Bool)) (hf : Function.Injective f) :
    k ≤ c := by
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hcard
  rw [← pow_mul, ← pow_mul] at hcard
  have h2 : B * k ≤ B * c := by
    by_contra h
    rw [not_le] at h
    exact absurd hcard (not_le.mpr (Nat.pow_lt_pow_right (by norm_num) h))
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

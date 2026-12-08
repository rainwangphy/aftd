import AFTD.Prelude

/-!
# nowhere_zero_of_congruent_mod6

Topic: graphs   Node: 83fc1b7a46d8

Provenance: helper lemma. folklore

If an integer valuation is congruent modulo 6 to a nowhere-zero Z/6Z valuation, then it is nowhere-zero.
-/

/-- Congruence modulo 6 to a nowhere-zero Z/6Z valuation implies nowhere-zero in integers. -/
theorem nowhere_zero_of_congruent_mod6 {E : Type*} (f : E → ZMod 6) (φ : E → ℤ) (hnz : ∀ e : E, f e ≠ 0) (hcong : ∀ e : E, (φ e : ZMod 6) = f e) : ∀ e : E, φ e ≠ 0 := by
  intro e he
  have h := hcong e
  rw [he] at h
  simp only [Int.cast_zero] at h
  exact hnz e h.symm

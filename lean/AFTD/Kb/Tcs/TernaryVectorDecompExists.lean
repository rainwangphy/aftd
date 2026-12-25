import AFTD.Prelude

/-!
# ternary_vector_decomp_exists

Topic: combinatorics   Node: f51709dd704c

Provenance: helper lemma. arXiv:2612.39091 Lemma 2.1

Every ternary vector z in {-1, 0, 1}^n can be written as the difference x - y of two binary vectors x, y in {0, 1}^n such that x = y if and only if z = 0.
-/

/-- Every ternary vector decomposes as the difference of two binary vectors. -/
lemma ternary_vector_decomp_exists (n : ℕ) (z : Fin n → ℤ)
    (hz : ∀ j, z j = -1 ∨ z j = 0 ∨ z j = 1) :
    ∃ x y : Fin n → ℤ, (∀ j, x j = 0 ∨ x j = 1) ∧ (∀ j, y j = 0 ∨ y j = 1) ∧
      x - y = z ∧ (x = y ↔ z = 0) := by
  let x : Fin n → ℤ := fun j => if z j = 1 then 1 else 0
  let y : Fin n → ℤ := fun j => if z j = -1 then 1 else 0
  have hxy : x - y = z := by
    ext j
    simp only [Pi.sub_apply, x, y]
    rcases hz j with h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
  refine ⟨x, y, ?_, ?_, hxy, ?_⟩
  · intro j
    dsimp [x]
    split_ifs <;> simp
  · intro j
    dsimp [y]
    split_ifs <;> simp
  · rw [← hxy, sub_eq_zero]

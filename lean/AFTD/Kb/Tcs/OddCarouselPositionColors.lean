import AFTD.Prelude

/-!
# odd_carousel_position_colors

Topic: combinatorics   Node: 9d50cdc1d447

Provenance: helper lemma. OP-3410, arXiv:2612.14000, Question 9.2(a). Helper for exists_tournament_carousel_copy_count_eq, adapting the construction in the OP-3412 technique note.

In any Boolean sequence indexed by Fin m with unequal consecutive entries, two positions have equal entries if and only if their indices have the same remainder modulo two.
-/

theorem odd_carousel_position_colors {m : ℕ} (c : Fin m → Bool)
    (step : ∀ (i : ℕ) (h : i+1 < m), c ⟨i, by omega⟩ ≠ c ⟨i+1,h⟩)
    (i j : Fin m) : c i = c j ↔ i.val % 2 = j.val % 2 := by
  let b := c ⟨0,lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩
  have flip : ∀ x y : Bool, x ≠ y → y = !x := by decide
  have hb (a : ℕ) (ha : a < m) :
      c ⟨a,ha⟩ = if a%2 = 0 then b else !b := by
    induction a with
    | zero => simp [b]
    | succ a ih =>
      have h := step a ha
      rw [ih (by omega)] at h
      by_cases he : a%2 = 0
      · rw [if_pos he] at h
        rw [if_neg (by omega : (a+1)%2 ≠ 0)]
        exact flip _ _ h
      · rw [if_neg he] at h
        rw [if_pos (by omega : (a+1)%2 = 0)]
        simpa using (flip _ _ h)
  rw [show c i = _ from hb i.val i.isLt, show c j = _ from hb j.val j.isLt]
  split_ifs <;> cases b <;> simp <;> omega

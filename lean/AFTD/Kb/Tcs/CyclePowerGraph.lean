import AFTD.Prelude

/-!
# cyclePowerGraph

Topic: graphs   Node: 56fc844d5595

Provenance: helper lemma. step towards rainbow_indep_diagonal_max_degree

The graph on ZMod (s*n) in which two vertices are adjacent when they differ by some j with 1 ≤ j < s.
-/

/-- The (s-1)-th power of the cycle on s*n vertices, modelled on ZMod (s*n). -/
def cyclePowerGraph (t n : ℕ) : SimpleGraph (ZMod (t * n)) where
  Adj x y := ∃ j : Fin t, 1 ≤ j.val ∧ (y = x + (j.val : ZMod (t * n)) ∨ x = y + (j.val : ZMod (t * n)))
  symm := ⟨by
    rintro x y ⟨j, hj, h | h⟩
    · exact ⟨j, hj, Or.inr h⟩
    · exact ⟨j, hj, Or.inl h⟩⟩
  loopless := ⟨by
    rintro x ⟨j, hj1, h | h⟩
    · have hj0 : (j.val : ZMod (t * n)) = 0 := by
        have h' : x + (j.val : ZMod (t * n)) = x + 0 := by rw [add_zero]; exact h.symm
        exact add_left_cancel h'
      have hdvd : t * n ∣ j.val := by
        rw [← ZMod.natCast_eq_zero_iff]; exact hj0
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at hdvd; omega
      · have hle : t * n ≤ j.val := Nat.le_of_dvd (by omega) hdvd
        have htle : t ≤ t * n := Nat.le_mul_of_pos_right t hn
        omega
    · have hj0 : (j.val : ZMod (t * n)) = 0 := by
        have h' : x + (j.val : ZMod (t * n)) = x + 0 := by rw [add_zero]; exact h.symm
        exact add_left_cancel h'
      have hdvd : t * n ∣ j.val := by
        rw [← ZMod.natCast_eq_zero_iff]; exact hj0
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at hdvd; omega
      · have hle : t * n ≤ j.val := Nat.le_of_dvd (by omega) hdvd
        have htle : t ≤ t * n := Nat.le_mul_of_pos_right t hn
        omega⟩

import AFTD.Prelude

/-!
# P_positions

Topic: combinatorial_games   Node: 0fe2e56b5cbe

Provenance: formalization of a published result. Source: arXiv:2612.03786 section 1

For a subtraction set S ⊆ (Fin n → ℕ), P_positions S is the set of P-positions (losing positions for the next player) in the normal-play subtraction game with moves S.
-/

/-- The set of P-positions in the n-pile subtraction game with subtraction set S. -/
noncomputable def P_positions {n : ℕ} (S : Set (Fin n → ℕ)) : Set (Fin n → ℕ) :=
  { x | WellFounded.fix (measure (fun (v : Fin n → ℕ) => ∑ i, v i)).wf
    (fun (x : Fin n → ℕ) (rec : ∀ y, (measure (fun (v : Fin n → ℕ) => ∑ i, v i)).rel y x → Prop) =>
      ∀ y s, s ∈ S → (hs : s ≠ 0) → (h : x = y + s) →
        ¬ rec y (by
          show (fun v => ∑ i, v i) y < (fun v => ∑ i, v i) x
          dsimp
          subst h
          change (∑ i, y i) < ∑ i, (y i + s i)
          rw [Finset.sum_add_distrib]
          obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
            contrapose! hs; ext i; exact hs i
          have : 0 < s i := Nat.pos_of_ne_zero hi
          have hpos : 0 < ∑ j, s j := lt_of_lt_of_le this (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
          omega)) x }

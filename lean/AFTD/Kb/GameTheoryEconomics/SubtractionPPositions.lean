import AFTD.Prelude

/-!
# subtraction_p_positions

Topic: combinatorial_games   Node: a22fe7bfdd86

Provenance: formalization of a published result. Source: arXiv:2612.03458 Section 2

For any natural number n, position x : Fin n → ℕ, and subtraction set S : Set (Fin n → ℕ), subtraction_p_positions S x holds if and only if for every move vector s ∈ S with s ≠ 0 and every position y : Fin n → ℕ such that x = y + s, y is not a P-position.
-/

/-- The predicate defining P-positions in an n-pile subtraction game with subtraction set S on Fin n → ℕ. -/
def subtraction_p_positions {n : ℕ} (S : Set (Fin n → ℕ)) (x : Fin n → ℕ) : Prop := ∀ s ∈ S, s ≠ 0 → ∀ y : Fin n → ℕ, x = y + s → ¬ subtraction_p_positions S y
termination_by (Finset.univ.sum x)
decreasing_by
  rename_i _hs hs0 hy
  subst hy
  have hpos : 0 < Finset.univ.sum s := by
    contrapose! hs0
    ext i
    dsimp
    have : s i ≤ Finset.univ.sum s := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hsum : Finset.univ.sum (y + s) = Finset.univ.sum y + Finset.univ.sum s := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  omega

import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubtractionGrundyEqZeroIff
import AFTD.Kb.GameTheoryEconomics.SubtractionLosingAddMoveNotLosing
import AFTD.Kb.GameTheoryEconomics.SubtractionGrundy

/-!
# three_move_subtraction_losing_iff

Topic: combinatorial_games   Node: cc1680588743

Provenance: helper lemma. arXiv:2612.36820, Proof of Theorem 3.1

Let 1 ≤ x < y < z be natural numbers and let P = {n ∈ ℕ | subtraction_grundy {x, y, z} n = 0} be the set of losing positions for the subtraction game with move set {x, y, z}. For every t ∈ P, the position t + y + z belongs to P if and only if t + y + z - x does not belong to P.
-/

/-- In a three-move subtraction game, t + y + z is losing if and only if t + y + z - x is winning, for any losing position t. -/
theorem three_move_subtraction_losing_iff
    (x y z : ℕ) (hx : 1 ≤ x) (hxy : x < y) (hyz : y < z) :
    let P : Set ℕ := {n | subtraction_grundy {x, y, z} n = 0}
    ∀ (t : ℕ) (_ : t ∈ P),
      (t + y + z ∈ P ↔ t + y + z - x ∉ P) := by
  intro P t ht
  have hS_fin : ({x, y, z} : Set ℕ).Finite := by simp
  have hx_pos : 0 < x := by omega
  have hy_pos : 0 < y := by omega
  have hz_pos : 0 < z := by omega
  have hx_mem : x ∈ ({x, y, z} : Set ℕ) := by simp
  have hy_mem : y ∈ ({x, y, z} : Set ℕ) := by simp
  have hz_mem : z ∈ ({x, y, z} : Set ℕ) := by simp
  have h_not_y : subtraction_grundy {x, y, z} (t + y) ≠ 0 :=
    subtraction_losing_add_move_not_losing {x, y, z} hS_fin t ht y hy_mem hy_pos
  have h_not_z : subtraction_grundy {x, y, z} (t + z) ≠ 0 :=
    subtraction_losing_add_move_not_losing {x, y, z} hS_fin t ht z hz_mem hz_pos
  have hy_sub : t + y + z - y = t + z := by omega
  have hz_sub : t + y + z - z = t + y := by omega
  have hx_le : x ≤ t + y + z := by omega
  constructor
  · intro h_in
    have h_iff := (subtraction_grundy_eq_zero_iff {x, y, z} hS_fin (t + y + z)).mp h_in
    have h_ne := h_iff x hx_mem hx_pos hx_le
    exact h_ne
  · intro h_not
    change subtraction_grundy {x, y, z} (t + y + z) = 0
    rw [subtraction_grundy_eq_zero_iff {x, y, z} hS_fin (t + y + z)]
    intro s hs hs_pos hs_le
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · exact h_not
    · rw [hy_sub]
      exact h_not_z
    · rw [hz_sub]
      exact h_not_y

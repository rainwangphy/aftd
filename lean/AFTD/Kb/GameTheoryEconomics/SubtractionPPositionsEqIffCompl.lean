import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PPositions

/-!
# subtraction_P_positions_eq_iff_compl

Topic: combinatorial_games   Node: 3312a8babec0

Provenance: formalization of a published result. Source: arXiv:2612.03786 Theorem 2.1

For any subtraction set S ⊆ (Fin n → ℕ) with 0 ∉ S, a set of positions W satisfies P_positions S = W if and only if the complement of W equals W + S.
-/

open scoped Pointwise

lemma subtraction_P_positions_eq_iff_compl_sum_lt_sum_add {n : ℕ} (y s : Fin n → ℕ) (hs : s ≠ 0) :
    (∑ i, y i) < ∑ i, (y + s) i := by
  have : ∑ i, (y + s) i = (∑ i, y i) + ∑ i, s i := by
    simp_rw [Pi.add_apply, Finset.sum_add_distrib]
  rw [this]
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
    contrapose! hs
    ext i
    exact hs i
  have : 0 < s i := Nat.pos_of_ne_zero hi
  have hpos : 0 < ∑ j, s j := lt_of_lt_of_le this (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  omega

lemma subtraction_P_positions_eq_iff_compl_mem_P_positions {n : ℕ} (S : Set (Fin n → ℕ)) (x : Fin n → ℕ) :
    x ∈ P_positions S ↔ ∀ y s, s ∈ S → (hs : s ≠ 0) → (h : x = y + s) → y ∉ P_positions S := by
  unfold P_positions
  simp only [Set.mem_ofPred_eq]
  rw [WellFounded.fix_eq]

lemma subtraction_P_positions_eq_iff_compl_mem_P_positions_of_ne_zero {n : ℕ} {S : Set (Fin n → ℕ)}
    (hS : ∀ s ∈ S, s ≠ 0) (x : Fin n → ℕ) :
    x ∈ P_positions S ↔ ∀ y s, s ∈ S → x = y + s → y ∉ P_positions S := by
  rw [subtraction_P_positions_eq_iff_compl_mem_P_positions]
  constructor
  · intro h y s hs hx
    exact h y s hs (hS s hs) hx
  · intro h y s hs _ hx
    exact h y s hs hx

lemma subtraction_P_positions_eq_iff_compl_compl_P_positions_eq_add {n : ℕ} {S : Set (Fin n → ℕ)}
    (hS : ∀ s ∈ S, s ≠ 0) :
    (P_positions S)ᶜ = P_positions S + S := by
  ext x
  rw [Set.mem_compl_iff, subtraction_P_positions_eq_iff_compl_mem_P_positions_of_ne_zero hS, Set.mem_add]
  push Not
  constructor
  · rintro ⟨y, s, hs, hx, hy⟩
    exact ⟨y, hy, s, hs, by rw [hx]⟩
  · rintro ⟨y, hy, s, hs, rfl⟩
    exact ⟨y, s, hs, rfl, hy⟩

open scoped Pointwise in
/-- Theorem 2.1: Characterization of the P-position set by Wᶜ = W + S. -/
theorem subtraction_P_positions_eq_iff_compl {n : ℕ} (S : Set (Fin n → ℕ))
    (hS : ∀ s ∈ S, s ≠ 0) (W : Set (Fin n → ℕ)) :
    P_positions S = W ↔ Wᶜ = W + S := by
  constructor
  · rintro rfl
    exact subtraction_P_positions_eq_iff_compl_compl_P_positions_eq_add hS
  · intro hW
    ext x
    have h_rec (k : ℕ) : ∀ x, (∑ i, x i) = k → (x ∈ P_positions S ↔ x ∈ W) := by
      intro x hx
      induction' k using Nat.strong_induction_on with k ih generalizing x
      rw [← not_iff_not, subtraction_P_positions_eq_iff_compl_mem_P_positions_of_ne_zero hS]
      push Not
      have hW_x : (x ∉ W) ↔ ∃ y ∈ W, ∃ s ∈ S, y + s = x := by
        have : (x ∉ W) ↔ x ∈ Wᶜ := Iff.rfl
        rw [this, hW, Set.mem_add]
      rw [hW_x]
      constructor
      · rintro ⟨y, s, hs, rfl, hy⟩
        have h_lt : (∑ i, y i) < ∑ i, (y + s) i :=
          subtraction_P_positions_eq_iff_compl_sum_lt_sum_add y s (hS s hs)
        have hy_W : y ∈ W := by
          subst hx
          rwa [← ih (∑ i, y i) h_lt y rfl]
        exact ⟨y, hy_W, s, hs, rfl⟩
      · rintro ⟨y, hy, s, hs, rfl⟩
        have h_lt : (∑ i, y i) < ∑ i, (y + s) i :=
          subtraction_P_positions_eq_iff_compl_sum_lt_sum_add y s (hS s hs)
        have hy_P : y ∈ P_positions S := by
          subst hx
          rwa [ih (∑ i, y i) h_lt y rfl]
        exact ⟨y, s, hs, rfl, hy_P⟩
    exact h_rec (∑ i, x i) x rfl

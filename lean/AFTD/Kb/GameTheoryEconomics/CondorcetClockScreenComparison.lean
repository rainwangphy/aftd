import AFTD.Prelude

/-!
# condorcet_clock_screen_comparison

Topic: social_choice   Node: 23ec51259399

Provenance: helper lemma. OP-4157, IN-2719. See state/campaigns/condorcet_four_tools/clock_screen.md.

Two groups are observed on the same finite probability space with tick length h. X and A are their no-signal events, R and D the ready events. Suppose every path silent in the first group is silent in the second. The second stays silent after retiring. If, among paths outside D, the first ring at each tick has mass at least h times the ready mass of the first group, then its raw cumulative credit through any such horizon is no larger than that of the second.
-/

theorem condorcet_clock_screen_comparison
    {Ω : Type*} [Fintype Ω] (n : ℕ) (h : ℝ) (hp : 0 ≤ h)
    (P : Set Ω → ℝ)
    (empty : P ∅ = 0)
    (add : ∀ A B, Disjoint A B → P (A ∪ B) = P A + P B)
    (mono : Monotone P)
    (X A R D : ℕ → Set Ω)
    (cut : ∀ j ≤ n, X j ⊆ A j)
    (stop : ∀ j < n, A j \ D j ⊆ A n)
    (decr : ∀ j < n, X (j+1) ⊆ X j)
    (ready : ∀ j < n, R j ⊆ X j)
    (haz : ∀ j < n, h * P (R j \ D j) ≤ P ((X j \ X (j+1)) \ D j)) :
    (∑ j ∈ Finset.range n, h * P (R j)) + P (X n) ≤
      (∑ j ∈ Finset.range n, h * P (D j)) + P (A n) := by
  have hP_nonneg : ∀ S : Set Ω, 0 ≤ P S := by
    intro S
    simpa [empty] using mono (Set.empty_subset S)
  have hstep : ∀ j, j < n →
      h * P (R j) ≤ h * P (D j) +
        (P (A n \ X (j + 1)) - P (A n \ X j)) := by
    intro j hj
    have hsubR : R j ⊆ D j ∪ (R j \ D j) := by
      intro x hx
      by_cases hxD : x ∈ D j
      · exact Or.inl hxD
      · exact Or.inr ⟨hx, hxD⟩
    have hdisjR : Disjoint (D j) (R j \ D j) := by
      rw [Set.disjoint_left]
      intro x hxD hxdiff
      exact hxdiff.2 hxD
    have hPR : P (R j) ≤ P (D j) + P (R j \ D j) := by
      calc P (R j) ≤ P (D j ∪ (R j \ D j)) := mono hsubR
        _ = P (D j) + P (R j \ D j) := add (D j) (R j \ D j) hdisjR
    have hmulR : h * P (R j) ≤
        h * P (D j) + h * P (R j \ D j) := by
      have h' := mul_le_mul_of_nonneg_left hPR hp
      simpa [mul_add] using h'
    let B : Set Ω := (X j \ X (j + 1)) \ D j
    let C : Set Ω := A n \ X (j + 1)
    let E : Set Ω := A n \ X j
    have hBCE : B ⊆ C \ E := by
      intro x hx
      rcases hx with ⟨⟨hxXj, hxXnext⟩, hxD⟩
      have hxAj : x ∈ A j := cut j (Nat.le_of_lt hj) hxXj
      have hxAn : x ∈ A n := stop j hj ⟨hxAj, hxD⟩
      exact ⟨⟨hxAn, hxXnext⟩, fun hxE => hxE.2 hxXj⟩
    have hEsubC : E ⊆ C := Set.sdiff_subset_sdiff_right (decr j hj)
    have hdisjEC : Disjoint E (C \ E) := by
      rw [Set.disjoint_left]
      intro x hxE hxCE
      exact hxCE.2 hxE
    have hsplitC : P C = P E + P (C \ E) := by
      have h' := add E (C \ E) hdisjEC
      have hunion : E ∪ (C \ E) = C := Set.union_sdiff_cancel hEsubC
      rwa [hunion] at h'
    have hPBleCE : P B ≤ P (C \ E) := mono hBCE
    have hPBbound : P B ≤ P C - P E := by linarith
    have hhaz' : h * P (R j \ D j) ≤ P B := by
      simpa [B] using haz j hj
    calc h * P (R j) ≤ h * P (D j) + h * P (R j \ D j) := hmulR
      _ ≤ h * P (D j) + P B := by linarith
      _ ≤ h * P (D j) + (P C - P E) := by linarith
      _ = h * P (D j) +
          (P (A n \ X (j + 1)) - P (A n \ X j)) := by simp [C, E]
  let f : ℕ → ℝ := fun j => P (A n \ X j)
  have hsum_le : ∑ j ∈ Finset.range n, h * P (R j) ≤
      ∑ j ∈ Finset.range n, (h * P (D j) + (f (j + 1) - f j)) := by
    apply Finset.sum_le_sum
    intro j hj
    exact hstep j (Finset.mem_range.mp hj)
  have htel : ∀ m : ℕ,
      ∑ j ∈ Finset.range m, (f (j + 1) - f j) = f m - f 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  have hsum_rewrite :
      ∑ j ∈ Finset.range n, (h * P (D j) + (f (j + 1) - f j)) =
        (∑ j ∈ Finset.range n, h * P (D j)) + (f n - f 0) := by
    rw [Finset.sum_add_distrib, htel n]
  rw [hsum_rewrite] at hsum_le
  dsimp only [f] at hsum_le
  have hE0_nonneg : 0 ≤ P (A n \ X 0) := hP_nonneg _
  have hXsubAn : X n ⊆ A n := cut n le_rfl
  have hdisjXn : Disjoint (A n \ X n) (X n) := by
    rw [Set.disjoint_left]
    intro x hx hxX
    exact hx.2 hxX
  have hdecomp : P (A n) = P (A n \ X n) + P (X n) := by
    have h' := add (A n \ X n) (X n) hdisjXn
    have hunion : (A n \ X n) ∪ X n = A n := by
      rw [Set.union_comm]
      exact Set.union_sdiff_cancel hXsubAn
    rwa [hunion] at h'
  linarith

import AFTD.Prelude

/-!
# l1_equilateral_rescale

Topic: combinatorics   Node: 33957c110e2f

Provenance: helper lemma. arXiv:2612.20038 Section 2

Let $d$ be a natural number. If a finite set $A \subset \mathbb{R}^d$ and a positive real number $c > 0$ satisfy that all distinct points $x, y \in A$ have Manhattan distance $\sum_{i=1}^d |x_i - y_i| = c$, then there exists a finite set $A' \subset \mathbb{R}^d$ of the same cardinality $|A'| = |A|$ such that all distinct points $x, y \in A'$ have Manhattan distance $\sum_{i=1}^d |x_i - y_i| = 1$.
-/

/-- A finite set in ℝ^d with pairwise l1 distance c > 0 can be rescaled to have pairwise l1 distance 1. -/
theorem l1_equilateral_rescale {d : ℕ} (A : Finset (Fin d → ℝ)) (c : ℝ) (hc : 0 < c)
    (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (∑ i : Fin d, |x i - y i|) = c) :
    ∃ (A' : Finset (Fin d → ℝ)),
      A'.card = A.card ∧
      ∀ x ∈ A', ∀ y ∈ A', x ≠ y → (∑ i : Fin d, |x i - y i|) = 1 := by
  let f : (Fin d → ℝ) → (Fin d → ℝ) := fun x i => c⁻¹ * x i
  have hf_inj : Function.Injective f := by
    intro x y h
    ext i
    have hi := congr_fun h i
    dsimp [f] at hi
    have hc0 : c⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hc)
    exact mul_left_cancel₀ hc0 hi
  use A.image f
  constructor
  · exact Finset.card_image_of_injective A hf_inj
  · intro x hx y hy hne
    rw [Finset.mem_image] at hx hy
    rcases hx with ⟨u, hu, rfl⟩
    rcases hy with ⟨v, hv, rfl⟩
    have huv : u ≠ v := by
      rintro rfl
      exact hne rfl
    have hdist := hA u hu v hv huv
    have hpos : 0 ≤ c⁻¹ := le_of_lt (inv_pos.mpr hc)
    have heq : ∀ i : Fin d, |f u i - f v i| = c⁻¹ * |u i - v i| := by
      intro i
      dsimp [f]
      rw [← mul_sub, abs_mul, abs_of_nonneg hpos]
    simp_rw [heq, ← Finset.mul_sum]
    rw [hdist, inv_mul_cancel₀ (ne_of_gt hc)]

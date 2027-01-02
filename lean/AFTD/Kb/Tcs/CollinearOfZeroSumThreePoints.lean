import AFTD.Prelude

/-!
# collinear_of_zero_sum_three_points

Topic: combinatorics   Node: 62ef112b2b81

Provenance: helper lemma. arXiv:2612.50041, Lemma 2.3

If a, b, c are pairwise distinct elements of a field F and s₁, s₂, s₃ are vectors such that (c - b) • s₁ + (a - c) • s₂ + (b - a) • s₃ = 0, then {s₁, s₂, s₃} are collinear.
-/

/-- Three vectors satisfying a zero-sum linear combination with non-zero coefficients summing to zero are collinear. -/
theorem collinear_of_zero_sum_three_points
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (a b c : F) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (s₁ s₂ s₃ : V)
    (h_sum : (c - b) • s₁ + (a - c) • s₂ + (b - a) • s₃ = 0) :
    Collinear F ({s₁, s₂, s₃} : Set V) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  use s₁, s₃ - s₁
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with hp | hp | hp
  · rw [hp]; exact ⟨0, by simp⟩
  · rw [hp]
    use ((b - a) / (c - a))
    change s₂ = ((b - a) / (c - a)) • (s₃ - s₁) + s₁
    have hca' : c - a ≠ 0 := sub_ne_zero.mpr hca
    rw [← smul_right_inj hca']
    rw [smul_add, smul_smul, mul_div_cancel₀ (b - a) hca', smul_sub]
    have h1 : a - c = -(c - a) := (neg_sub c a).symm
    have h_sum' : (c - b) • s₁ + -((c - a) • s₂) + (b - a) • s₃ = 0 := by
      rwa [h1, neg_smul] at h_sum
    have h2 : (c - a) • s₂ = (c - b) • s₁ + (b - a) • s₃ := by
      calc (c - a) • s₂ = -((c - b) • s₁ + -((c - a) • s₂) + (b - a) • s₃) + (c - b) • s₁ + (b - a) • s₃ := by abel
      _ = -0 + (c - b) • s₁ + (b - a) • s₃ := by rw [h_sum']
      _ = (c - b) • s₁ + (b - a) • s₃ := by abel
    rw [h2]
    have h3 : c - b = -(b - a) + (c - a) := by ring
    rw [h3, add_smul, neg_smul]
    abel
  · rw [hp]; exact ⟨1, by simp⟩

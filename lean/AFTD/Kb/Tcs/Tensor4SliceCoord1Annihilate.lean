import AFTD.Prelude

/-!
# tensor4_slice_coord1_annihilate

Topic: combinatorics   Node: e3e2f2d208c8

Provenance: helper lemma. arXiv:2612.39280 Lemma 5.1 (lines 593-595)

Let F be a commutative ring and n ∈ ℕ. If f : Fin n → F and g : Fin n → Fin n → Fin n → F define a coordinate-1 rank-one 4-tensor S(i₁, i₂, i₃, i₄) = f(i₁) * g(i₂, i₃, i₄), and e₁ : Fin n → F is orthogonal to f (i.e. ∑ j, e₁(j) * f(j) = 0), then for any vectors e₂, e₃, e₄ : Fin n → F, the 4-fold contraction ∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, e₁(i₁) * e₂(i₂) * e₃(i₃) * e₄(i₄) * (f(i₁) * g(i₂, i₃, i₄)) equals 0.
-/

open BigOperators in
/-- A multilinear contraction of a coordinate-1 rank-one 4-tensor slice vanishes if the first vector factor is orthogonal to the slice's one-variable factor. -/
theorem tensor4_slice_coord1_annihilate
    {n : ℕ} {F : Type*} [CommRing F]
    (f : Fin n → F) (g : Fin n → Fin n → Fin n → F)
    (e₁ e₂ e₃ e₄ : Fin n → F)
    (h_orth : ∑ j, e₁ j * f j = 0) :
    ∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, e₁ i₁ * e₂ i₂ * e₃ i₃ * e₄ i₄ * (f i₁ * g i₂ i₃ i₄) = 0 := by
  have h_inner (i₁ : Fin n) :
      (∑ i₂, ∑ i₃, ∑ i₄, e₁ i₁ * e₂ i₂ * e₃ i₃ * e₄ i₄ * (f i₁ * g i₂ i₃ i₄)) =
      (e₁ i₁ * f i₁) * (∑ i₂, ∑ i₃, ∑ i₄, e₂ i₂ * e₃ i₃ * e₄ i₄ * g i₂ i₃ i₄) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i₂ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i₃ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i₄ _
    ring
  simp_rw [h_inner]
  rw [← Finset.sum_mul, h_orth, zero_mul]

import AFTD.Prelude

/-!
# tensor4_slice_rank

Topic: combinatorics   Node: 14e48cfd4400

Provenance: formalization of a published result. Source: arXiv:2612.39280 Section 5; Notes on the Slice Rank of Tensors (2016)

The slice rank of a 4-tensor T : [n]^4 → F is the minimum number of rank-one coordinate slices (tensors factoring as a function of one coordinate times a function of the other three) whose sum equals T.
-/

open BigOperators in
/-- The slice rank of a 4-tensor: the minimum number of rank-one coordinate slices whose sum equals the tensor. -/
noncomputable def tensor4_slice_rank {n : ℕ} {F : Type*} [AddCommMonoid F] [Mul F]
    (T : Fin n → Fin n → Fin n → Fin n → F) : ℕ := sInf { r : ℕ | ∃ S : Fin r → (Fin n → Fin n → Fin n → Fin n → F),
    (∀ k, (∃ (f : Fin n → F) (g : Fin n → Fin n → Fin n → F), ∀ i₁ i₂ i₃ i₄, S k i₁ i₂ i₃ i₄ = f i₁ * g i₂ i₃ i₄) ∨
          (∃ (f : Fin n → F) (g : Fin n → Fin n → Fin n → F), ∀ i₁ i₂ i₃ i₄, S k i₁ i₂ i₃ i₄ = f i₂ * g i₁ i₃ i₄) ∨
          (∃ (f : Fin n → F) (g : Fin n → Fin n → Fin n → F), ∀ i₁ i₂ i₃ i₄, S k i₁ i₂ i₃ i₄ = f i₃ * g i₁ i₂ i₄) ∨
          (∃ (f : Fin n → F) (g : Fin n → Fin n → Fin n → F), ∀ i₁ i₂ i₃ i₄, S k i₁ i₂ i₃ i₄ = f i₄ * g i₁ i₂ i₃)) ∧
    (∀ i₁ i₂ i₃ i₄, T i₁ i₂ i₃ i₄ = ∑ k, S k i₁ i₂ i₃ i₄) }

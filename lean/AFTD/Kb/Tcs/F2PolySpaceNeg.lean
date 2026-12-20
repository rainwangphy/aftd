import AFTD.Prelude
import AFTD.Kb.Tcs.F2PolySpace

/-!
# f2_poly_space_neg

Topic: combinatorics   Node: 2203649920b2

Provenance: helper lemma. arXiv:2612.27199, Section 2

For any natural number n and any negative integer k < 0, the subspace of multilinear polynomials of degree at most k on F_2^n is the zero subspace.
-/

/-- The multilinear polynomial subspace on F_2^n of negative degree is the zero subspace. -/
theorem f2_poly_space_neg (n : ℕ) (k : ℤ) (hk : k < 0) : f2_poly_space n k = ⊥ := by
  rw [f2_poly_space]
  have hset : {f : (Fin n → ZMod 2) → ZMod 2 |
      ∃ S : Finset (Fin n), (S.card : ℤ) ≤ k ∧ f = fun x => ∏ i ∈ S, x i} = ∅ := by
    ext f
    change (∃ S : Finset (Fin n), (S.card : ℤ) ≤ k ∧ f = fun x => ∏ i ∈ S, x i) ↔ False
    constructor
    · rintro ⟨S, hS, rfl⟩
      omega
    · simp
  rw [hset]
  simp

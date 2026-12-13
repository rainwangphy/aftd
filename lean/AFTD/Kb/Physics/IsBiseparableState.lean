import AFTD.Prelude

/-!
# is_biseparable_state

Topic: statistical_mechanics   Node: 174af59681e4

Provenance: formalization of a published result. Source: arXiv:1107.4863, Eq. (1)

Given n : ℕ and a matrix M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ, is_biseparable_state n M holds if there exists decomp : {A : Finset (Fin n) // A.Nonempty ∧ A ≠ Finset.univ} → Matrix (Fin n → Bool) (Fin n → Bool) ℂ such that M = ∑ A, decomp A and for each A, decomp A is a finite sum over i : Fin k of outer products of vectors ψ i that factor across A as ψ i x = u (fun ⟨a, _⟩ => x a) * v (fun ⟨b, _⟩ => x b).
-/

/-- A complex matrix M is biseparable if it is a sum over nontrivial cuts A of matrices that each factor into product states across A. -/
def is_biseparable_state (n : ℕ) (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop := ∃ (decomp : {A : Finset (Fin n) // A.Nonempty ∧ A ≠ Finset.univ} → Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
    (∀ A, ∃ (k : ℕ) (ψ : Fin k → (Fin n → Bool) → ℂ),
      (∀ i, ∃ (u : (A.val → Bool) → ℂ) (v : ({j : Fin n // j ∉ A.val} → Bool) → ℂ),
        ∀ x : Fin n → Bool, ψ i x = u (fun ⟨a, _⟩ => x a) * v (fun ⟨b, _⟩ => x b)) ∧
      decomp A = ∑ i : Fin k, (fun x y => ψ i x * star (ψ i y))) ∧
    M = ∑ A, decomp A

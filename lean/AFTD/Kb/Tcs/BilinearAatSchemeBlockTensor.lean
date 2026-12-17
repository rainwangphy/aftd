import AFTD.Prelude
import AFTD.Kb.Tcs.BilinearAATScheme

/-!
# bilinear_aat_scheme_block_tensor

Topic: algebraic_complexity   Node: c6dbfc455c6e

Provenance: formalization of a published result. Source: arXiv:2612.24224 Section 2.1, Equation (3)

For a BilinearAATScheme s over a commutative ring R and indices i, j : Fin b, bilinear_aat_scheme_block_tensor s i j is the matrix of size (b*b) by (b*b) given by the sum over t : Fin g of s.α i j t • (u_t v_tᵀ) + s.β i j t • (v_t u_tᵀ) plus the sum over t : Fin q of s.γ i j t • (w_t w_tᵀ), where the outer product of matrices M and N has entry at ((p₁, p₂), (q₁, q₂)) equal to M p₁ p₂ * N q₁ q₂.
-/

/-- The reconstructed tensor for block (i, j) in a bilinear scheme for A Aᵀ. -/
def bilinear_aat_scheme_block_tensor {R : Type*} [CommRing R] {b g q : ℕ}
    (s : BilinearAATScheme b g q R) (i j : Fin b) :
    Matrix (Fin b × Fin b) (Fin b × Fin b) R :=
  (∑ t : Fin g, s.α i j t • (fun (p q : Fin b × Fin b) => s.u t p.1 p.2 * s.v t q.1 q.2)) +
  (∑ t : Fin g, s.β i j t • (fun (p q : Fin b × Fin b) => s.v t p.1 p.2 * s.u t q.1 q.2)) +
  (∑ t : Fin q, s.γ i j t • (fun (p q : Fin b × Fin b) => s.w t p.1 p.2 * s.w t q.1 q.2))

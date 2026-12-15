import AFTD.Prelude
import AFTD.Kb.Tcs.ForestRealStable
import AFTD.Kb.Tcs.ForestGramPolynomial
import AFTD.Kb.Tcs.ForestBlockMatrix
import AFTD.Kb.Tcs.ForestEdgePolynomial

/-!
# forest_disjoint_reduction

Topic: combinatorics   Node: 5d7d85347133

Provenance: formalization of a published result. Source: arXiv:2612.21051, (5.1) and conditions (I) and (II) preceding Lemma 6.1, specialized to edges 01 and 23 in Section 8. Represent the rank-one positive semidefinite Hermitian matrices by nonzero complex rows w with B=wᴴw. Label classes by Fin 4, allowing empty labels. A single edge survives unless it loops, and the pair survives unless either loops or they become parallel. Use the principal minor formula of forest_block_determinant for the determinant.

For a complex m by 4 matrix W and a real-linear map Ψ from real polynomials in m variables to real polynomials in two variables, forest_disjoint_reduction W Ψ means that every row of W is nonzero and both of the following hold. For every π from Fin 4 to Fin 4 there exist real a,b,c,d such that Ψ applied to forest_gram_polynomial W (forest_block_matrix π) equals forest_edge_polynomial a b c d, a,b,c are nonnegative, d≥1, b≤0 if π 0=π 1 and b≤1 otherwise, c≤0 if π 2=π 3 and c≤1 otherwise, and a≥1 if π 0≠π 1 and π 2≠π 3 and neither (π 0=π 2 and π 1=π 3) nor (π 0=π 3 and π 1=π 2) holds. Also, for every input polynomial p of individual degrees at most 1 and total degree at most 4 with all coefficients nonnegative, forest_real_stable p implies forest_real_stable (Ψ p).
-/

open Finset Matrix Filter Topology
open scoped ComplexOrder Matrix
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000

def forest_disjoint_reduction {m : ℕ} (W : Matrix (Fin m) (Fin 4) ℂ)
    (Ψ : MvPolynomial (Fin m) ℝ →ₗ[ℝ] MvPolynomial (Fin 2) ℝ) : Prop :=
  (∀ i, W i ≠ 0) ∧
  (∀ π : Fin 4 → Fin 4, ∃ a b c d : ℝ,
    Ψ (forest_gram_polynomial W (forest_block_matrix π)) = forest_edge_polynomial a b c d ∧
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 1 ≤ d ∧
    (if π 0 ≠ π 1 ∧ π 2 ≠ π 3 ∧
        ¬ ((π 0 = π 2 ∧ π 1 = π 3) ∨ (π 0 = π 3 ∧ π 1 = π 2)) then 1 else 0) ≤ a ∧
    b ≤ (if π 0 = π 1 then 0 else 1) ∧ c ≤ (if π 2 = π 3 then 0 else 1)) ∧
  ∀ p : MvPolynomial (Fin m) ℝ, (∀ i, p.degreeOf i ≤ 1) →
    (∀ s, 0 ≤ p.coeff s) → p.totalDegree ≤ 4 → forest_real_stable p →
      forest_real_stable (Ψ p)

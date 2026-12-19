import AFTD.Prelude
import AFTD.Kb.Tcs.NotSchurChannelWorstMixedUnitaryRankUpperBound

/-!
# not_schur_channel_worst_mixed_unitary_rank_exact_square

Topic: quantum   Node: 0e6a7e57eb94

Provenance: original. Related work: OP-3980, proposed here. Compare arXiv:2003.14405, §5 for Schur channels and https://mathdiscoveries.org/results/schur-mixed-unitary-rank-odd-prime for the odd-prime construction. The proposed universal upper bound is AFTD’s own conjecture.

The following universal assertion is false. For every integer r ≥ 2 both of the following hold. First, for every integer n ≥ r, every toroidal complex positive semidefinite n by n matrix C with diagonal entries one and ordinary rank r has toroidal rank at most (r−1)²+1. Second, there exists a toroidal complex positive semidefinite square matrix of order 2r−1 with diagonal entries one, ordinary rank r and toroidal rank exactly (r−1)²+1. Here a toroidal matrix is one that can be written as a convex combination of finitely many outer products u u† of complex vectors with every coordinate of modulus one, using strictly positive real weights summing to one. Its toroidal rank is the least number of terms in such a representation.
-/

open scoped BigOperators ComplexOrder in

theorem not_schur_channel_worst_mixed_unitary_rank_exact_square :
    ¬ (∀ r : ℕ, 2 ≤ r →
    (∀ (n : ℕ) (hn : r ≤ n) (C : Matrix (Fin n) (Fin n) ℂ),
      (C.PosSemidef ∧ (∀ i, C i i = 1)) →
      (∃ (N : ℕ) (p : Fin N → ℝ) (u : Fin N → Fin n → ℂ),
        (∀ j, 0 < p j) ∧ (∑ j, p j = 1) ∧ (∀ j k, ‖u j k‖ = 1) ∧
        C = ∑ j, (p j : ℂ) • Matrix.vecMulVec (u j) (star (u j))) →
      C.rank = r →
      sInf {N : ℕ | ∃ (p : Fin N → ℝ) (u : Fin N → Fin n → ℂ),
        (∀ j, 0 < p j) ∧ (∑ j, p j = 1) ∧ (∀ j k, ‖u j k‖ = 1) ∧
        C = ∑ j, (p j : ℂ) • Matrix.vecMulVec (u j) (star (u j))} ≤ (r - 1) ^ 2 + 1) ∧
    (∃ (C : Matrix (Fin (2 * r - 1)) (Fin (2 * r - 1)) ℂ),
      (C.PosSemidef ∧ (∀ i, C i i = 1)) ∧
      (∃ (N : ℕ) (p : Fin N → ℝ) (u : Fin N → Fin (2 * r - 1) → ℂ),
        (∀ j, 0 < p j) ∧ (∑ j, p j = 1) ∧ (∀ j k, ‖u j k‖ = 1) ∧
        C = ∑ j, (p j : ℂ) • Matrix.vecMulVec (u j) (star (u j))) ∧
      C.rank = r ∧
      sInf {N : ℕ | ∃ (p : Fin N → ℝ) (u : Fin N → Fin (2 * r - 1) → ℂ),
        (∀ j, 0 < p j) ∧ (∑ j, p j = 1) ∧ (∀ j k, ‖u j k‖ = 1) ∧
        C = ∑ j, (p j : ℂ) • Matrix.vecMulVec (u j) (star (u j))} = (r - 1) ^ 2 + 1)) := by
  intro h
  exact not_schur_channel_worst_mixed_unitary_rank_upper_bound (fun r hr => (h r hr).1)

import AFTD.Prelude
import AFTD.Kb.Tcs.OddCharTwoIsUnit
import AFTD.Kb.Tcs.FiniteLocalRingOddCharNegOneSumTwoSquares
import AFTD.Kb.Tcs.SymmetricMatrixFactorizationOfIsUnitTwoOfSumSqNegOne

/-!
# symmetric_matrix_factorization_finite_chain_ring_odd_char

Topic: information   Node: 762df6357a57

Provenance: formalization of a published result. Source: arXiv:2612.11326 Proposition 3.2

Let R be a finite chain ring of odd characteristic. Then for every symmetric n × n matrix A over R, there exists a natural number m and an n × m matrix B over R such that B * Bᵀ = A.
-/

/-- Existence of symmetric matrix factorization A = B * Bᵀ for some n × m matrix B over finite chain rings of odd characteristic. -/
theorem symmetric_matrix_factorization_finite_chain_ring_odd_char
    {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R] [Nontrivial R] [Finite R]
    [PreValuationRing R] (h_odd : Odd (ringChar R)) (A : Matrix n n R)
    (hA : Matrix.transpose A = A) :
    ∃ (m : ℕ) (B : Matrix n (Fin m) R), B * Matrix.transpose B = A := by
  letI : IsLocalRing R :=
    { exists_pair_ne := Nontrivial.exists_pair_ne
      isUnit_or_isUnit_of_add_one := by
        intro a b hab
        obtain ⟨c, hc | hc⟩ := PreValuationRing.cond a b
        · left
          apply isUnit_of_dvd_one
          refine ⟨1 + c, ?_⟩
          calc
            1 = a + b := hab.symm
            _ = a + a * c := by rw [hc]
            _ = a * (1 + c) := by ring
        · right
          apply isUnit_of_dvd_one
          refine ⟨c + 1, ?_⟩
          calc
            1 = a + b := hab.symm
            _ = b * c + b := by rw [hc]
            _ = b * (c + 1) := by ring }
  exact symmetric_matrix_factorization_of_isUnit_two_of_sum_sq_neg_one
    (odd_char_two_isUnit h_odd)
    (finite_local_ring_odd_char_neg_one_sum_two_squares h_odd)
    A hA

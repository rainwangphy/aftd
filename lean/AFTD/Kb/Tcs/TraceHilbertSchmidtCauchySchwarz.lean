import AFTD.Prelude

/-!
# trace_hilbert_schmidt_cauchy_schwarz

Topic: quantum   Node: c74e1777c99c

Provenance: helper lemma. arXiv:2612.05055 Appendix D.1

For any two Hermitian complex matrices A and B of the same finite dimension, the square of the real part of Tr(A * B) is at most the real part of Tr(A^2) times the real part of Tr(B^2).
-/

open Matrix

def trace_hilbert_schmidt_cauchy_schwarz_vec {d : Type*} (A : Matrix d d ℂ) : (d × d) × Bool → ℝ
  | ((i, j), false) => (A i j).re
  | ((i, j), true) => (A i j).im

lemma trace_hilbert_schmidt_cauchy_schwarz_sum_bool (g : Bool → ℝ) :
    ∑ b : Bool, g b = g false + g true := by
  have h : (Finset.univ : Finset Bool) = [false, true].toFinset := by decide
  rw [h]
  simp

lemma trace_hilbert_schmidt_cauchy_schwarz_sum_vec_mul {d : Type*} [Fintype d] (A B : Matrix d d ℂ) :
    ∑ k : (d × d) × Bool, trace_hilbert_schmidt_cauchy_schwarz_vec A k * trace_hilbert_schmidt_cauchy_schwarz_vec B k =
    ∑ i : d, ∑ j : d, ((A i j).re * (B i j).re + (A i j).im * (B i j).im) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, trace_hilbert_schmidt_cauchy_schwarz_sum_bool, trace_hilbert_schmidt_cauchy_schwarz_vec]

lemma trace_hilbert_schmidt_cauchy_schwarz_sum_vec_sq {d : Type*} [Fintype d] (A : Matrix d d ℂ) :
    ∑ k : (d × d) × Bool, (trace_hilbert_schmidt_cauchy_schwarz_vec A k) ^ 2 =
    ∑ i : d, ∑ j : d, ((A i j).re ^ 2 + (A i j).im ^ 2) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, trace_hilbert_schmidt_cauchy_schwarz_sum_bool, trace_hilbert_schmidt_cauchy_schwarz_vec]

lemma trace_hilbert_schmidt_cauchy_schwarz_trace_mul_re {d : Type*} [Fintype d] (A B : Matrix d d ℂ) (hB : B.IsHermitian) :
    (A * B).trace.re = ∑ i : d, ∑ j : d, ((A i j).re * (B i j).re + (A i j).im * (B i j).im) := by
  simp only [trace, diag_apply, mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h := hB.apply j i
  rw [← h]
  simp [Complex.mul_re]

lemma trace_hilbert_schmidt_cauchy_schwarz_trace_sq_re {d : Type*} [Fintype d] [DecidableEq d] (A : Matrix d d ℂ) (hA : A.IsHermitian) :
    (A ^ 2).trace.re = ∑ i : d, ∑ j : d, ((A i j).re ^ 2 + (A i j).im ^ 2) := by
  rw [sq, trace_hilbert_schmidt_cauchy_schwarz_trace_mul_re A A hA]
  simp only [sq]

/-- Cauchy-Schwarz inequality for the Hilbert-Schmidt inner product of Hermitian matrices. -/
theorem trace_hilbert_schmidt_cauchy_schwarz {d : Type*} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A * B).trace.re) ^ 2 ≤ (A ^ 2).trace.re * (B ^ 2).trace.re := by
  rw [trace_hilbert_schmidt_cauchy_schwarz_trace_mul_re A B hB, ← trace_hilbert_schmidt_cauchy_schwarz_sum_vec_mul]
  rw [trace_hilbert_schmidt_cauchy_schwarz_trace_sq_re A hA, ← trace_hilbert_schmidt_cauchy_schwarz_sum_vec_sq]
  rw [trace_hilbert_schmidt_cauchy_schwarz_trace_sq_re B hB, ← trace_hilbert_schmidt_cauchy_schwarz_sum_vec_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (trace_hilbert_schmidt_cauchy_schwarz_vec A) (trace_hilbert_schmidt_cauchy_schwarz_vec B)

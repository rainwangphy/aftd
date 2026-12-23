import AFTD.Prelude

/-!
# trace_mul_eq_one_of_unbiased

Topic: quantum_mechanics   Node: 6b90c0f60b76

Provenance: helper lemma. knowledgebase

For natural numbers r and q with 0 < q, and complex r-by-r matrices P and Q, if P * P = P, the trace of P is the complex number q, and P * Q * P = (1 / (q : ℂ)) • P, then the trace of P * Q equals 1.
-/

/-- Trace product of mutually unbiased rank-q projections is 1. -/
theorem trace_mul_eq_one_of_unbiased {r q : ℕ} (hq : 0 < q)
    (P Q : Matrix (Fin r) (Fin r) ℂ)
    (hP_proj : P * P = P) (hP_tr : P.trace = (q : ℂ))
    (h_mub : P * Q * P = (1 / (q : ℂ)) • P) :
    (P * Q).trace = 1 := by
  have h1 : (P * Q * P).trace = (P * Q).trace := by
    calc
      (P * Q * P).trace = (P * (P * Q)).trace := by rw [Matrix.trace_mul_comm (P * Q) P]
      _ = ((P * P) * Q).trace := by rw [Matrix.mul_assoc]
      _ = (P * Q).trace := by rw [hP_proj]
  have h2 : (P * Q * P).trace = 1 := by
    rw [h_mub, Matrix.trace_smul, hP_tr]
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hq)
    exact one_div_mul_cancel hq_ne
  rw [← h1, h2]

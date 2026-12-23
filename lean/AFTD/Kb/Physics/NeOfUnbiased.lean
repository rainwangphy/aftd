import AFTD.Prelude

/-!
# ne_of_unbiased

Topic: quantum_mechanics   Node: b7441075567b

Provenance: helper lemma. knowledgebase

For natural numbers r and q with 2 ≤ q, and complex r-by-r matrices P and Q, if P * P = P, the trace of P is the complex number q, and P * Q * P = (1 / (q : ℂ)) • P, then P ≠ Q.
-/

/-- Mutually unbiased rank-q projections with q >= 2 are distinct. -/
theorem ne_of_unbiased {r q : ℕ} (hq : 2 ≤ q)
    (P Q : Matrix (Fin r) (Fin r) ℂ)
    (hP_proj : P * P = P) (hP_tr : P.trace = (q : ℂ))
    (h_mub : P * Q * P = (1 / (q : ℂ)) • P) :
    P ≠ Q := by
  intro h
  subst h
  have hP3 : P * P * P = P := by
    rw [hP_proj, hP_proj]
  have h_eq : P = (1 / (q : ℂ)) • P := by
    rw [← h_mub, hP3]
  have h_tr : P.trace = ((1 / (q : ℂ)) • P).trace := by
    congr 1
  rw [Matrix.trace_smul, hP_tr] at h_tr
  have hq_ne_zero : (q : ℂ) ≠ 0 := by
    norm_cast
    omega
  rw [smul_eq_mul, one_div_mul_cancel hq_ne_zero] at h_tr
  have : q = 1 := by
    exact_mod_cast h_tr
  omega

import AFTD.Prelude

/-!
# three_observable_sq_sum_trace

Topic: quantum   Node: 47e8b91ceeeb

Provenance: helper lemma. folklore

For every natural number n and every family A : Fin 3 → Matrix (Fin n) (Fin n) ℂ of complex matrices satisfying trace(A i * A j) = 1 when i = j and 0 otherwise, the trace of the sum of squares ∑ j, A j * A j is equal to 3.
-/

/-- The trace of the sum of squares of three trace-orthonormal matrices is 3. -/
theorem three_observable_sq_sum_trace {n : ℕ}
    (A : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (horth : ∀ i j, (A i * A j).trace = if i = j then 1 else 0) :
    (∑ j : Fin 3, A j * A j).trace = 3 := by
  simp [Matrix.trace_sum, horth]

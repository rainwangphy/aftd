import AFTD.Prelude
import AFTD.Kb.Tcs.HermiteMapDerivativeSucc

/-!
# hermite_map_three_term

Topic: online_algorithms   Node: 394180841725

Provenance: helper lemma. step towards prior_blind_uniform_contention_four_order_plateaus

The real probabilists' Hermite polynomials satisfy H_{n+2}(X) = X H_{n+1}(X) - (n+1) H_n(X).
-/

-- none

/-- Three-term recurrence `H_{n+2} = X H_{n+1} - (n+1) H_n` for the mapped probabilists' Hermite polynomials. -/
theorem hermite_map_three_term (n : ℕ) :
    (Polynomial.hermite (n + 2)).map (Int.castRingHom ℝ) =
      Polynomial.X * (Polynomial.hermite (n + 1)).map (Int.castRingHom ℝ) -
        (n + 1 : ℝ) • (Polynomial.hermite n).map (Int.castRingHom ℝ) := by
  have h : Polynomial.hermite (n+2) = Polynomial.X * Polynomial.hermite (n+1) -
      Polynomial.derivative (Polynomial.hermite (n+1)) := Polynomial.hermite_succ (n+1)
  rw [h, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, ← Polynomial.derivative_map,
    hermite_map_derivative_succ]

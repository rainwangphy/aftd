import AFTD.Prelude
import AFTD.Kb.Tcs.HermiteMapDerivativeSucc

/-!
# hermite_map_eval_neg

Topic: online_algorithms   Node: 45c0b072abb0

Provenance: helper lemma. step towards prior_blind_uniform_contention_four_order_plateaus

Evaluating the nth real probabilists' Hermite polynomial at -x gives (-1)^n times its value at x.
-/

-- none

/-- Parity of the mapped probabilists' Hermite polynomials: `H_n(-x) = (-1)^n H_n(x)`. -/
theorem hermite_map_eval_neg (n : ℕ) (x : ℝ) :
    Polynomial.eval (-x) ((Polynomial.hermite n).map (Int.castRingHom ℝ)) =
      (-1 : ℝ) ^ n * Polynomial.eval x ((Polynomial.hermite n).map (Int.castRingHom ℝ)) := by
  have hs : ∀ n : ℕ, (Polynomial.hermite (n+1)).map (Int.castRingHom ℝ) =
      Polynomial.X * (Polynomial.hermite n).map (Int.castRingHom ℝ) -
        Polynomial.derivative ((Polynomial.hermite n).map (Int.castRingHom ℝ)) := by
    intro n
    simp only [Polynomial.hermite_succ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.derivative_map]
  have key : ∀ n : ℕ, ((Polynomial.hermite n).map (Int.castRingHom ℝ)).comp (-Polynomial.X) =
      Polynomial.C ((-1:ℝ)^n) * (Polynomial.hermite n).map (Int.castRingHom ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hd : (Polynomial.derivative ((Polynomial.hermite n).map (Int.castRingHom ℝ))).comp (-Polynomial.X) =
          -(Polynomial.C ((-1:ℝ)^n) * Polynomial.derivative ((Polynomial.hermite n).map (Int.castRingHom ℝ))) := by
        have h := Polynomial.derivative_comp ((Polynomial.hermite n).map (Int.castRingHom ℝ)) (-Polynomial.X)
        rw [ih] at h
        simp only [Polynomial.derivative_neg, Polynomial.derivative_X, Polynomial.derivative_mul,
          Polynomial.derivative_C, zero_mul, zero_add, neg_mul, one_mul] at h
        linear_combination h
      rw [hs n, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp, ih, hd,
        pow_succ, Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_1]
      ring
  have h := congrArg (Polynomial.eval x) (key n)
  simpa [Polynomial.eval_comp] using h

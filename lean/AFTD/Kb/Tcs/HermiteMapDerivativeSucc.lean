import AFTD.Prelude

/-!
# hermite_map_derivative_succ

Topic: online_algorithms   Node: 2d9b0ff03d95

Provenance: helper lemma. step towards prior_blind_uniform_contention_four_order_plateaus

The derivative of the (n+1)st probabilists' Hermite polynomial (as a real polynomial) is n+1 times the nth one.
-/

-- none

/-- Derivative relation `H'_{n+1} = (n+1) H_n` for the mapped monic probabilists' Hermite polynomials. -/
theorem hermite_map_derivative_succ (n : ℕ) :
    Polynomial.derivative ((Polynomial.hermite (n + 1)).map (Int.castRingHom ℝ)) =
      (n + 1 : ℝ) • (Polynomial.hermite n).map (Int.castRingHom ℝ) := by
  have hs : ∀ n : ℕ, (Polynomial.hermite (n+1)).map (Int.castRingHom ℝ) =
      Polynomial.X * (Polynomial.hermite n).map (Int.castRingHom ℝ) -
        Polynomial.derivative ((Polynomial.hermite n).map (Int.castRingHom ℝ)) := by
    intro n
    simp only [Polynomial.hermite_succ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.derivative_map]
  have key : ∀ n : ℕ, Polynomial.derivative ((Polynomial.hermite (n+1)).map (Int.castRingHom ℝ)) =
      Polynomial.C ((n:ℝ)+1) * (Polynomial.hermite n).map (Int.castRingHom ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hB := hs n
      rw [hs (n+1), Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_X, one_mul, ih, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add]
      have hc : Polynomial.C (((n+1:ℕ):ℝ)+1) = Polynomial.C ((n:ℝ)+1) + 1 := by
        push_cast; simp
      rw [hc]
      linear_combination (-(Polynomial.C ((n:ℝ)+1))) * hB
  rw [Polynomial.smul_eq_C_mul]
  exact key n

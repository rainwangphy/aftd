import AFTD.Prelude
import AFTD.Kb.Tcs.MaxSatObjectiveFunction

/-!
# max_sat_limiting_opt

Topic: approximation   Node: b69478ab8b54

Provenance: formalization of a published result. Source: arXiv:2611.38240, Lemma A.2

The maximum value of the limiting objective function F(x) over Boolean fraction assignments x ∈ [0, 1]^r.
-/

/-- Maximum value of the limiting objective function F(x) over [0, 1]^r. -/
noncomputable def max_sat_limiting_opt (r m : ℕ) (w : Fin m → ℝ) (p q : Fin m → Fin r → ℕ) : ℝ := sSup (Set.range (fun x : { x : Fin r → ℝ // ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 } =>
    max_sat_objective_function r m w p q x.val))

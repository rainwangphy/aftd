import AFTD.Prelude

/-!
# max_sat_objective_function

Topic: approximation   Node: a72c6d524767

Provenance: formalization of a published result. Source: arXiv:2611.38240, Lemma A.2

For an instance construction with r variable families and m clause types with clause weights w_t and counts p_{ti}, q_{ti} of positive and negative literals from family i, the limiting objective function F : [0, 1]^r → ℝ is F(x) = ∑_{t=1}^m w_t (1 - ∏_{i=1}^r (1 - x_i)^{p_{ti}} x_i^{q_{ti}}).
-/

/-- Objective function F(x) for symmetric MAX SAT instance constructions. -/
def max_sat_objective_function (r m : ℕ) (w : Fin m → ℝ) (p q : Fin m → Fin r → ℕ)
    (x : Fin r → ℝ) : ℝ := ∑ t : Fin m, w t * (1 - ∏ i : Fin r, (1 - x i) ^ (p t i) * (x i) ^ (q t i))

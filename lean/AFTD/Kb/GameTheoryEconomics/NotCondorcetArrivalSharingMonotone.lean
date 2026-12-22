import AFTD.Prelude

/-!
# not_condorcet_arrival_sharing_monotone

Topic: social_choice   Node: 3f8a126608a2

Provenance: helper lemma. OP-4157, IN-2563. Counterexample within a diagnostic model of random arrivals for the finite local fold approach to the election question in https://hexagonmath.org/pdf/2611.00898v1 . The model is an independent construction. No implication for the finite election is assumed.

In the ideal arrival model, sharing a single input X can decrease the expectation of the minimum of two gate outputs compared with using separate copies. Here X has time e with probability 1−u and time one otherwise. The first gate uses X and three independent inputs of time a with probability 1−v and one otherwise. The second gate uses X alone. An independent gate retains time t with probability t and returns one otherwise. The inequality written using the two conditional payoffs does not hold for all single-atom stationary parameters 0 < v < u < 1.
-/

set_option maxHeartbeats 1800000

theorem not_condorcet_arrival_sharing_monotone :
    ¬ ∀ u v : ℚ, 0 < v → v < u → u < 1 →
      let e := 1/(1+u+u^2+u^3)
      let a := 1/(1+v+v^2+v^3)
      let single := fun t : ℚ => t^2 + (1-t)
      let pay := fun s t : ℚ => min s t*(s*t) + s^2*(1-t) + t^2*(1-s) + (1-s)*(1-t)
      let mix := fun t : ℚ => (1-u)*pay t e + u*single t
      (1-u)*mix e + u*((1-v^3)*mix a + v^3*mix 1) ≤
        (1-u)*pay e e + u*((1-v^3)*single a + v^3) := by
  intro h
  have he := h (9/10) (1/2) (by norm_num) (by norm_num) (by norm_num)
  norm_num at he

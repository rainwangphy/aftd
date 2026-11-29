import AFTD.Prelude
import AFTD.Kb.Tcs.ArrivalWalkErrorBoundLtOneEighth
import AFTD.Kb.Tcs.ArrivalNatCeilOfDistLtOne
import AFTD.Kb.Tcs.ArrivalRoutingInflowMap

/-!
# arrival_exact_departure_counts_eq_ceil_discounted

Topic: algorithms   Node: 2139d544f70a

Provenance: formalization of a published result. Source: arXiv:2611.33785 Lemma 2.2

In a periodic routing network with finite internal vertex type V with decidable equality, absorbing terminal type S, origin o : V, positive period lengths d : V → ℕ satisfying 1 ≤ d v for all v : V, and routing outflow function r : V → ℝ → Sum V S → ℝ, let u : V → ℕ be a departure count vector satisfying ∑ v, u v ≤ Fintype.card V * ∏ v : V, d v. Let q : ℝ be the discount factor q = 1 - 1 / (4 * ((Fintype.card V * ∏ v : V, d v : ℝ) ^ 2)), and let x : V → ℝ satisfy x = Pi.single o 1 + q • arrival_routing_inflow_map r x, x ≤ fun v => (u v : ℝ), and (∑ v : V, ((u v : ℝ) - x v)) ≤ (1 - q) * ((∑ v, u v : ℝ) * ((∑ v, u v : ℝ) - 1) / 2). Then u v = Nat.ceil (x v) for every v : V.
-/

/-- On a stopping periodic routing network with discount q = 1 - 1/(4*M^2), exact departure counts equal the ceiling of the discounted fixed point. -/
theorem arrival_exact_departure_counts_eq_ceil_discounted
    {V S : Type*} [Fintype V] [DecidableEq V]
    (o : V) (d : V → ℕ) (hd : ∀ v, 1 ≤ d v)
    (r : V → ℝ → Sum V S → ℝ)
    (u : V → ℕ)
    (x : V → ℝ)
    (q : ℝ)
    (hq : q = 1 - 1 / (4 * ((Fintype.card V * ∏ v : V, d v : ℝ) ^ 2)))
    (hT : ∑ v, u v ≤ Fintype.card V * ∏ v : V, d v)
    (hx : x = Pi.single o 1 + q • arrival_routing_inflow_map r x)
    (hle_u : x ≤ fun v => (u v : ℝ))
    (herr : (∑ v : V, ((u v : ℝ) - x v)) ≤
      (1 - q) * ((∑ v, u v : ℝ) * ((∑ v, u v : ℝ) - 1) / 2)) :
    ∀ v : V, u v = Nat.ceil (x v) := by
  have hV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨o⟩
  have hd_prod : 1 ≤ ∏ v : V, d v := Finset.one_le_prod' (fun v _ => hd v)
  have hM : 1 ≤ Fintype.card V * ∏ v : V, d v := Nat.mul_le_mul hV hd_prod
  have hbound := arrival_walk_error_bound_lt_one_eighth (Fintype.card V * ∏ v : V, d v) (∑ v, u v) hM hT
  rw [hq] at herr
  rw [Nat.cast_mul, Nat.cast_sum] at hbound
  have h_sum_lt : ∑ v : V, ((u v : ℝ) - x v) < 1 / 8 := lt_of_le_of_lt herr hbound
  intro v
  have hnonneg : ∀ w : V, 0 ≤ (u w : ℝ) - x w := by
    intro w
    have := hle_u w
    linarith
  have hle_sum : (u v : ℝ) - x v ≤ ∑ w : V, ((u w : ℝ) - x w) :=
    Finset.single_le_sum (fun w _ => hnonneg w) (Finset.mem_univ v)
  have hlt_one : (u v : ℝ) - x v < 1 := by linarith
  exact arrival_nat_ceil_of_dist_lt_one (u v) (x v) (hle_u v) hlt_one

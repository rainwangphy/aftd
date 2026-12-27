import AFTD.Prelude

/-!
# LinePcTspInstance

Topic: online_algorithms   Node: 84b05db912ae

Provenance: formalization of a published result. Source: arXiv:2612.40366 Section 2 and Section 5

A finite instance of the Prophet Prize-Collecting Traveling Salesman Problem on the line metric with depot at 0, consisting of n requests, a finite set of locations V with non-negative rejection penalties w, and independent request distributions given by probability mass functions over Option V.
-/

/-- An instance of Prophet Prize-Collecting TSP on the line metric with depot at 0. -/
structure LinePcTspInstance where
  n : ℕ
  V : Type
  fintypeV : Fintype V
  decEqV : DecidableEq V
  loc : V → ℝ
  w : V → ℝ
  w_nonneg : ∀ v, 0 ≤ w v
  pmf : Fin n → Option V → ℝ
  pmf_nonneg : ∀ i o, 0 ≤ pmf i o
  pmf_sum : ∀ i, ∑ o : Option V, pmf i o = 1

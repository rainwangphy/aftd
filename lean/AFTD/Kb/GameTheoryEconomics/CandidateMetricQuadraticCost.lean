import AFTD.Prelude

/-!
# candidate_metric_quadratic_cost

Topic: social_choice   Node: e992cd965460

Provenance: original. Related work: arXiv:2610.26535

Given a finite type of voters $V$, a type of candidates $C$, and a pseudometric space on $V \oplus C$, the quadratic social cost of a candidate $c \in C$ is defined as $\sum_{v \in V} \operatorname{dist}(v, c)^2$.
-/

/-- Sum of squared distances from all voters to a candidate in a metric profile. -/
noncomputable def candidate_metric_quadratic_cost (V : Type*) [Fintype V]
    {C : Type*} [PseudoMetricSpace (V ⊕ C)] (c : C) : ℝ := ∑ v : V, (dist (Sum.inl v) (Sum.inr c)) ^ 2

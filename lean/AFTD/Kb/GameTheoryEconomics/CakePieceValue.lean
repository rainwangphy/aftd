import AFTD.Prelude

/-!
# cake_piece_value

Topic: fair_division   Node: bd26f388bf01

Provenance: formalization of a published result. Source: Robertson-Webb query model as in A Deterministic Polynomial-Query Protocol for Envy-Free Cake Cutting, arXiv:2611.30002, and Aziz and Mackenzie, arXiv:1604.03655

Let n be a natural number; the agents are the elements of Fin n. Let μ assign to every agent i in Fin n a measure μ i on ℝ (a MeasureTheory.Measure ℝ). Given a natural number k, an infinite sequence t : ℕ → ℝ of cut points, a function owner : Fin k → Fin n and two agents i, j in Fin n, define the real number (not an extended nonnegative real) that is the value to agent i of the bundle of agent j: the sum over all pieces l in Fin k with owner l = j of the real-valued measure (μ i).real of the closed interval [t(l), t(l+1)].
-/

noncomputable def cake_piece_value {n : ℕ} (μ : Fin n → MeasureTheory.Measure ℝ) (k : ℕ) (t : ℕ → ℝ)
    (owner : Fin k → Fin n) (i j : Fin n) : ℝ :=
  ∑ l : Fin k, if owner l = j then (μ i).real (Set.Icc (t l) (t (l + 1))) else 0

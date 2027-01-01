import AFTD.Prelude

/-!
# hedonic_utility

Topic: general_equilibrium   Node: 3a5172a116d3

Provenance: formalization of a published result. Source: arXiv:2612.44645 Sec. 2

Given a simple graph G on a type V, an equivalence relation π on V (a Setoid V), and a vertex i : V, hedonic_utility G π i is the rational number defined as the ratio of the cardinality (Set.ncard) of the set of neighbors of i in G that belong to the equivalence class of i under π, to the cardinality (Set.ncard) of that equivalence class.
-/

/-- The utility of agent i in its coalition under partition π in graph G. -/
noncomputable def hedonic_utility {V : Type*} (G : SimpleGraph V) (π : Setoid V) (i : V) : ℚ := let C := {j : V | π.r i j}
  (Set.ncard (G.neighborSet i ∩ C) : ℚ) / (Set.ncard C : ℚ)

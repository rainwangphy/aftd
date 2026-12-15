import AFTD.Prelude

/-!
# tree_graph_state_extremal_tilts

Topic: quantum_mechanics   Node: 25d85488ba5e

Provenance: formalization of a published result. Source: arXiv:2612.15830; OP-3622

For a natural number n, a real number t, and an index i : Fin n, the extremal tilt configuration tree_graph_state_extremal_tilts n t i is the complex number equal to -t (cast to ℂ) if n is even, and if n is odd, equal to t (cast to ℂ) when i.val = n - 1 and -t (cast to ℂ) otherwise.
-/

/-- The extremal tilt configuration b_n(t) on Fin n with values in ℂ. -/
def tree_graph_state_extremal_tilts (n : ℕ) (t : ℝ) (i : Fin n) : ℂ := if Even n then (-t : ℂ)
  else if i.val = n - 1 then (t : ℂ) else (-t : ℂ)

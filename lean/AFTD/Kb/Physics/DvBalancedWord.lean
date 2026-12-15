import AFTD.Prelude

/-!
# dv_balanced_word

Topic: quantum_mechanics   Node: 4fd4e6fb0529

Provenance: formalization of a published result. Source: folklore

The balanced binary word of parameters n and m, represented as a List Bool of length n whose i-th element (for 0 ≤ i < n) is true if ((i + 1) * m) / n - (i * m) / n = 1 and false otherwise.
-/

/-- The balanced binary word of length n with m ones, b_i = floor((i+1)m/n) - floor(im/n). -/
def dv_balanced_word (n m : ℕ) : List Bool :=
  (List.range n).map (fun i => decide (((i + 1) * m) / n - (i * m) / n = 1))

import AFTD.Prelude

/-!
# hcube_char

Topic: combinatorics   Node: 30bcab96be6a

Provenance: helper lemma. step towards op_4225_capsule_trade_even_lower_bound

The character of the hypercube indexed by a set S of coordinates: the function on Q_N taking the value 1 or -1 according to the parity of the sum of the coordinates in S.
-/

/-- Hypercube character chi_S(x) = (-1)^{sum over S of x_i}, valued in {1, -1}. -/
def hcube_char (N : ℕ) (S : Finset (Fin N)) (x : Fin N → ZMod 2) : ℝ := if (∑ i ∈ S, x i) = 0 then (1 : ℝ) else (-1 : ℝ)

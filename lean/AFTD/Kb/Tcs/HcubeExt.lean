import AFTD.Prelude

/-!
# hcube_ext

Topic: combinatorics   Node: ce50829df28c

Provenance: helper lemma. step towards op_4225_capsule_trade_even_lower_bound

The extension map of the paper: for x in Q_n and p in ZMod 2, hcube_ext n p x is the vertex of Q_{n+1} obtained by appending the parity-check coordinate (sum of the coordinates of x) plus p. Thus p = 0 lands on an even vertex, p = 1 on an odd vertex.
-/

/-- Extend a vertex of Q_n to Q_{n+1} by appending the parity coordinate plus p. -/
def hcube_ext (n : ℕ) (p : ZMod 2) (x : Fin n → ZMod 2) : Fin (n + 1) → ZMod 2 := Fin.snoc x ((∑ i : Fin n, x i) + p)

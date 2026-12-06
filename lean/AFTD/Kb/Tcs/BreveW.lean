import AFTD.Prelude

/-!
# breve_w

Topic: automata   Node: 50988b63c618

Provenance: formalization of a published result. Source: arXiv:2612.05989 Definition 22

For natural numbers m and i, the word breve_w m i over alphabet Fin 2 is defined as b a a^{4i} b a^{4(m-i)}, where 0 represents a and 1 represents b.
-/

/-- The special witness word breve_w m i = b a a^{4i} b a^{4(m-i)} over alphabet Fin 2 where 0 is a and 1 is b (Definition 22). -/
def breve_w (m : ℕ) (i : ℕ) : List (Fin 2) := [1, 0] ++ List.replicate (4 * i) 0 ++ [1] ++ List.replicate (4 * (m - i)) 0

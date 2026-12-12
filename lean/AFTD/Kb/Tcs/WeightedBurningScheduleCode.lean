import AFTD.Prelude

/-!
# weighted_burning_schedule_code

Topic: approximation   Node: 8a100815b8b3

Provenance: helper lemma. Helper encoding serving OP-2881 (arXiv:2612.02839 (Vertex-Weighted Graph Burning: Bounds and Algorithms), Section 5); the bit layout is a choice made here.

Bit-string code of a burning schedule: takes n : ℕ and a list s of vertices in Fin n (the sources in the order of the rounds) and returns the concatenation, over the entries v of s in order, of v in unary (v.val times true, then false). The code is injective, and its length is at most (n) * (length of s).
-/

def weighted_burning_schedule_code (n : ℕ) (s : List (Fin n)) : List Bool :=
  s.flatMap (fun v : Fin n => List.replicate v.val true ++ [false])

import AFTD.Prelude

/-!
# necklace_barrier_word

Topic: fair_division   Node: 6c278b5af3be

Provenance: original. Related work: arXiv:2612.09956, Section 4.7

The three-parameter barrier necklace word N(r, q, t) defined as the list of Booleans [true] ++ List.replicate t false ++ List.replicate q true ++ List.replicate (t - 2) false ++ (List.replicate r (List.replicate q true ++ List.replicate (t + 1) false)).flatten.
-/

/-- The three-parameter barrier necklace word N(r, q, t) = b a^t b^q a^(t-2) (b^q a^(t+1))^r. -/
def necklace_barrier_word (r q t : ℕ) : List Bool :=
  [true] ++ List.replicate t false ++ List.replicate q true ++ List.replicate (t - 2) false ++
    (List.replicate r (List.replicate q true ++ List.replicate (t + 1) false)).flatten

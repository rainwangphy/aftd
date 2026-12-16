import AFTD.Prelude

/-!
# even_parity_three

Topic: learning   Node: 3de39d6fa827

Provenance: original. Related work: AFTD open problem OP-3800 (a question raised here, building on arXiv:2612.23478, Lemma 39 and Theorem 2); the class named in the entry.

even_parity_three is the set of functions h : Fin 3 → Bool with (h 0 xor h 1) xor h 2 = false, i.e. the four words 000, 011, 101, 110.
-/

def even_parity_three : Set (Fin 3 → Bool) :=
  {h | xor (xor (h 0) (h 1)) (h 2) = false}

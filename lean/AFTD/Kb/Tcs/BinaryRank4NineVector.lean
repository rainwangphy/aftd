import AFTD.Prelude

/-!
# binary_rank4_nine_vector

Topic: combinatorics   Node: 8963b8fa95fc

Provenance: formalization of a published result. Source: scout/2612-26857-coherent-colorings-of-matroids.md:1342

The function binary_rank4_nine_vector : Fin 9 → (Fin 4 → ZMod 2) mapping the elements 0, 1, 2, 3, 4, 5, 6, 7, 8 of Fin 9 respectively to the column vectors ![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 1, 1], ![1, 1, 0, 1], ![1, 1, 1, 0], and ![1, 1, 1, 1] in Fin 4 → ZMod 2.
-/

/-- The function mapping elements 0..8 of Fin 9 to column vectors in Fin 4 → ZMod 2. -/
def binary_rank4_nine_vector : Fin 9 → (Fin 4 → ZMod 2) := fun i => match i with
  | 0 => ![1, 0, 0, 0] -- x
  | 1 => ![1, 0, 0, 0] -- p
  | 2 => ![0, 1, 0, 0] -- a
  | 3 => ![0, 0, 1, 0] -- b
  | 4 => ![0, 0, 0, 1] -- c
  | 5 => ![1, 0, 1, 1] -- d
  | 6 => ![1, 1, 0, 1] -- e
  | 7 => ![1, 1, 1, 0] -- f
  | 8 => ![1, 1, 1, 1] -- y

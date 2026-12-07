import AFTD.Prelude
import AFTD.Kb.Tcs.InsertZeros

/-!
# zero_cyclic_insertion_number

Topic: combinatorics   Node: 746976a63cda

Provenance: formalization of a published result. Source: arXiv:2612.05172 Definition 3.1

For binary words u, v of length n, the insertion number K_0(u, v) is the minimum of the sum of x over all insertion vectors x in N^n such that the words obtained by inserting x_i zeros after each position i are cyclically equivalent.
-/

/-- The minimum number of zeros inserted into each of two length-n binary words to make them cyclically equivalent. -/
noncomputable def zero_cyclic_insertion_number (n : ℕ) (u v : Fin n → Bool) : ℕ := sInf { ∑ i, x i | (x : Fin n → ℕ) (_ : (insertZeros n u x).IsRotated (insertZeros n v x)) }

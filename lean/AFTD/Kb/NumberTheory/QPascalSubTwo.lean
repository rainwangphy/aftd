import AFTD.Prelude

/-!
# q_pascal_sub_two

Topic: elementary_number_theory   Node: b60db0c4f9d3

Provenance: formalization of a published result. Source: scout/2612-49327-proof-of-the-polynomial-identity-underlying-the-vec-m-versi.md:170

For a vector u in N^ν and an index A in Fin ν, the vector u - 2 e_A has A-th component u_A - 2 and all other components unchanged.
-/

/-- The vector u - 2 e_A. -/
def q_pascal_sub_two {ν : ℕ} (u : Fin ν → ℕ) (A : Fin ν) : Fin ν → ℕ := fun i => if i = A then u A - 2 else u i

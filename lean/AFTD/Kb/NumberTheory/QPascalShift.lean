import AFTD.Prelude

/-!
# q_pascal_shift

Topic: elementary_number_theory   Node: 726c4d5cfbb5

Provenance: formalization of a published result. Source: scout/2612-49327-proof-of-the-polynomial-identity-underlying-the-vec-m-versi.md:170

For a vector u in N^ν and an index A in Fin ν, the shifted vector u - 2 e_A + e_{A-1} + e_{A+1} has A-th component u_A - 2, (A+1)-st component u_{A+1} + 1, (A-1)-st component u_{A-1} + 1 if A > 0 (treating e_{-1} = 0), and all other components unchanged.
-/

/-- The vector u - 2 e_A + e_{A-1} + e_{A+1} with e_{-1} = 0. -/
def q_pascal_shift {ν : ℕ} (u : Fin ν → ℕ) (A : Fin ν) : Fin ν → ℕ := fun i => if i = A then u A - 2 else if i.val = A.val + 1 then u i + 1 else if A.val > 0 ∧ i.val = A.val - 1 then u i + 1 else u i

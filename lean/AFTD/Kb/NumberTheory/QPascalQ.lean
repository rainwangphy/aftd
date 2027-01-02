import AFTD.Prelude
import AFTD.Kb.NumberTheory.QPascalL

/-!
# q_pascal_q

Topic: elementary_number_theory   Node: 433279c32401

Provenance: formalization of a published result. Source: scout/2612-49327-proof-of-the-polynomial-identity-underlying-the-vec-m-versi.md:164

For a vector u in N^ν, the quadratic form Q(u) is (1/4) ∑_{j=0}^{ν-1} L_j(u)^2.
-/

/-- The quadratic form Q(u) = (1/4) ∑_{j ∈ Fin ν} L_j(u)^2. -/
def q_pascal_q {ν : ℕ} (u : Fin ν → ℕ) : ℚ := (∑ j : Fin ν, ((q_pascal_l u j : ℚ) ^ 2)) / 4

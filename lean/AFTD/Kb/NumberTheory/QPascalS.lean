import AFTD.Prelude
import AFTD.Kb.NumberTheory.QPascalL

/-!
# q_pascal_s

Topic: elementary_number_theory   Node: 1b09259b6afe

Provenance: formalization of a published result. Source: scout/2612-49327-proof-of-the-polynomial-identity-underlying-the-vec-m-versi.md:107

For a vector u in N^ν and an index A in Fin ν, the linear form S_A(u) is the sum of L_k(u) over all k ≤ A.
-/

/-- The linear form S_A(u) = ∑_{k ≤ A} L_k(u) for u ∈ ℕ^ν and A ∈ Fin ν. -/
def q_pascal_s {ν : ℕ} (u : Fin ν → ℕ) (A : Fin ν) : ℕ := ∑ k ∈ Finset.univ.filter (fun k : Fin ν => k ≤ A), q_pascal_l u k

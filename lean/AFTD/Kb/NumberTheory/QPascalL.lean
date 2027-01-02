import AFTD.Prelude

/-!
# q_pascal_l

Topic: elementary_number_theory   Node: 2361a285c382

Provenance: formalization of a published result. Source: scout/2612-49327-proof-of-the-polynomial-identity-underlying-the-vec-m-versi.md:107

For a vector u in N^ν and an index j in Fin ν, the linear form L_j(u) is the sum of u_k over all k ≥ j.
-/

/-- The linear form L_j(u) summing u_k for k ≥ j. -/
def q_pascal_l {ν : ℕ} (u : Fin ν → ℕ) (j : Fin ν) : ℕ := ∑ k ∈ Finset.univ.filter (fun k : Fin ν => j ≤ k), u k

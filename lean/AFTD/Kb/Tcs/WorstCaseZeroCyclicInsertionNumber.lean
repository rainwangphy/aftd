import AFTD.Prelude
import AFTD.Kb.Tcs.ZeroCyclicInsertionNumber

/-!
# worst_case_zero_cyclic_insertion_number

Topic: combinatorics   Node: 0a75d45d6034

Provenance: formalization of a published result. Source: arXiv:2612.05172 Section 1

For n >= 1, the worst-case zero-cyclic insertion number M_0(n) is the maximum of K_0(u, v) over all binary words u, v of length n having the same Hamming weight.
-/

/-- The worst-case minimum number M_0(n) of zeros inserted into two length-n binary words of equal Hamming weight to make them cyclically equivalent. -/
noncomputable def worst_case_zero_cyclic_insertion_number (n : ℕ) : ℕ := Finset.univ.sup (fun (uv : (Fin n → Bool) × (Fin n → Bool)) =>
    if hammingNorm uv.1 = hammingNorm uv.2 then zero_cyclic_insertion_number n uv.1 uv.2 else 0)

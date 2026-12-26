import AFTD.Prelude

/-!
# binary_code_min_redundancy

Topic: information   Node: 0e8934e2f850

Provenance: formalization of a published result. Source: arXiv:2612.41005 Section I and III

The minimum redundancy r_2(k, d) of a binary linear code of dimension k and minimum distance at least d is the infimum of n - k over binary linear codes of dimension k and minimum distance at least d.
-/

/-- The minimum redundancy r_2(k, d) of a binary linear code of dimension k and minimum distance at least d is the infimum of n - k over all such codes. -/
noncomputable def binary_code_min_redundancy (k d : ℕ) : ℕ :=
  sInf { r : ℕ | ∃ (n : ℕ) (C : Submodule (ZMod 2) (Fin n → ZMod 2)),
    Module.finrank (ZMod 2) C = k ∧ (∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) ∧ r = n - k }

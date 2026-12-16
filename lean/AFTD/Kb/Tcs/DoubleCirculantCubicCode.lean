import AFTD.Prelude
import AFTD.Kb.Tcs.CirculantCubicMatrix

/-!
# double_circulant_cubic_code

Topic: information   Node: 71b116f1711e

Provenance: formalization of a published result. Source: arXiv:2612.19877, Eq. (6)

For a natural number p with [NeZero p], the binary double circulant cubic residue code CP ⊆ (ZMod p ⊕ ZMod p) → ZMod 2 is the set of all codewords of the form (α, α A₁) for α : ZMod p → ZMod 2, where A₁ is the circulant cubic residue matrix.
-/

/-- Binary double circulant cubic residue code CP modulo p. -/
def double_circulant_cubic_code (p : ℕ) [NeZero p] : Set ((ZMod p ⊕ ZMod p) → ZMod 2) := Set.range (fun α => Sum.elim α (Matrix.vecMul α (circulant_cubic_matrix p)))

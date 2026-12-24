import AFTD.Prelude

/-!
# walsh_hadamard

Topic: communication   Node: 567e466540ea

Provenance: formalization of a published result. Source: arXiv:2612.35214 Section 2.3

The Walsh-Hadamard matrix of order 2^n is the (2^n) × (2^n) real matrix whose (x,y) entry is (-1)^{⟨x,y⟩}, where ⟨x,y⟩ is the parity of the bitwise inner product of x and y.
-/

/-- The Walsh-Hadamard sign matrix of order 2^n with entries determined by the parity of the bitwise inner product. -/
def walsh_hadamard (n : ℕ) : Matrix (Fin (2^n)) (Fin (2^n)) ℝ := fun x y ↦ if (∑ i : Fin n, if x.val.testBit i.val && y.val.testBit i.val then 1 else 0) % 2 = 1 then -1 else 1

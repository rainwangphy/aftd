import AFTD.Prelude

/-!
# inner_product

Topic: communication   Node: 32c60f8a33e3

Provenance: formalization of a published result. Source: scout/2612-35214-inner-product-is-hard-for-randomized-pp-protocols.md:461

The inner product function IP_n : Fin (2^n) → Fin (2^n) → Bool computes the parity of the bitwise AND of two integers of bit-length n.
-/

/-- The inner product modulo two of two n-bit strings represented as elements of Fin (2^n). -/
def inner_product (n : ℕ) (x y : Fin (2^n)) : Bool :=
  decide ((∑ i : Fin n, if (x.val.testBit i.val && y.val.testBit i.val) then 1 else 0) % 2 = 1)

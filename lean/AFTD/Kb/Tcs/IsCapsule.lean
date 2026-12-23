import AFTD.Prelude

/-!
# is_capsule

Topic: combinatorics   Node: bef8a185ddc4

Provenance: formalization of a published result. Source: arXiv:2612.33404, Definition 2

A subset K of the binary hypercube Q_n is a capsule if K is the union of two radius-1 Hamming balls whose centers are at Hamming distance 1 or 2.
-/

/-- A capsule in the binary hypercube is the union of two radius-1 Hamming balls whose centers are at distance 1 or 2. -/
def is_capsule (n : ℕ) (K : Finset (Fin n → ZMod 2)) : Prop :=
  ∃ a b : Fin n → ZMod 2, (hammingDist a b = 1 ∨ hammingDist a b = 2) ∧
    K = Finset.univ.filter (fun y => hammingDist a y ≤ 1 ∨ hammingDist b y ≤ 1)

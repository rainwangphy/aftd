import AFTD.Prelude

/-!
# carousel_phi

Topic: graphs   Node: 806ea06b9f30

Provenance: formalization of a published result. Source: arXiv:2612.30319 Theorem 4

The doubling map φ on ℤ_n defined by φ(i) = 2i modulo n.
-/

/-- The doubling map φ on ZMod n defined by φ(i) = 2 * i. -/
def carousel_phi (n : ℕ) (i : ZMod n) : ZMod n := 2 * i

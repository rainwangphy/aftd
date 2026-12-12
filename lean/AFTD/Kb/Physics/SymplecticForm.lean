import AFTD.Prelude

/-!
# symplectic_form

Topic: quantum_mechanics   Node: 861318f82cee

Provenance: formalization of a published result. Source: arXiv:2608.03102, §III

For a prime p and dimension N, the standard symplectic bilinear form on (Fin N → ZMod p) × (Fin N → ZMod p) is defined by sum_{i : Fin N} (v.1 i * v'.2 i - v.2 i * v'.1 i).
-/

/-- The standard symplectic bilinear form on (F_p^N) x (F_p^N) defined by x · z' - z · x'. -/
def symplectic_form (p N : ℕ) [Fact p.Prime]
    (v v' : (Fin N → ZMod p) × (Fin N → ZMod p)) : ZMod p := ∑ i : Fin N, (v.1 i * v'.2 i - v.2 i * v'.1 i)

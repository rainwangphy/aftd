import AFTD.Prelude
import AFTD.Kb.Physics.SymplecticForm

/-!
# is_symplectic_totally_isotropic

Topic: quantum_mechanics   Node: 2eb3be551308

Provenance: formalization of a published result. Source: arXiv:2608.03102, §III

For a prime p and dimension N, a subspace L of (Fin N → ZMod p) × (Fin N → ZMod p) is totally isotropic for symplectic_form p N if symplectic_form p N u v = 0 for all u, v in L.
-/

/-- A submodule of (F_p^N) x (F_p^N) is totally isotropic if the symplectic form vanishes identically on it. -/
def is_symplectic_totally_isotropic (p N : ℕ) [Fact p.Prime]
    (L : Submodule (ZMod p) ((Fin N → ZMod p) × (Fin N → ZMod p))) : Prop := ∀ u ∈ L, ∀ v ∈ L, symplectic_form p N u v = 0

import AFTD.Prelude
import AFTD.Kb.Physics.IsSymplecticTotallyIsotropic

/-!
# lagrangian_subspaces

Topic: quantum_mechanics   Node: cc3e1aaf3666

Provenance: formalization of a published result. Source: arXiv:2608.03102, §III, Eq. (12)

For a prime p and dimension N, lagrangian_subspaces p N is the Finset of all N-dimensional totally isotropic (Lagrangian) submodules L of (Fin N → ZMod p) × (Fin N → ZMod p) over ZMod p satisfying is_symplectic_totally_isotropic p N L.
-/

/-- The finite set of all N-dimensional totally isotropic (Lagrangian) subspaces of (F_p^N) x (F_p^N). -/
noncomputable def lagrangian_subspaces (p N : ℕ) [Fact p.Prime] :
    Finset (Submodule (ZMod p) ((Fin N → ZMod p) × (Fin N → ZMod p))) := open scoped Classical in
  Finset.filter (fun L => Module.finrank (ZMod p) L = N ∧ is_symplectic_totally_isotropic p N L) Finset.univ

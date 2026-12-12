import AFTD.Prelude
import AFTD.Kb.Physics.SupportedSubspace

/-!
# bipartite_cut_entropy

Topic: quantum_mechanics   Node: 754f9024681b

Provenance: formalization of a published result. Source: arXiv:2608.03102, §III.2, Eq. (16)

For a subspace L and party D, the bipartite cut entropy is s_D = |D| - dim(L ∩ V_D).
-/

/-- The bipartite cut entropy s_D = |D| - dim(L ∩ V_D). -/
noncomputable def bipartite_cut_entropy (p N : ℕ) [Fact p.Prime]
    (L : Submodule (ZMod p) ((Fin N → ZMod p) × (Fin N → ZMod p))) (D : Finset (Fin N)) : ℕ := D.card - Module.finrank (ZMod p) ↥(L ⊓ supported_subspace p N D)

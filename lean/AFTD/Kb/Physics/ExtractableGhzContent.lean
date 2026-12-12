import AFTD.Prelude
import AFTD.Kb.Physics.SupportedSubspace

/-!
# extractable_ghz_content

Topic: quantum_mechanics   Node: 95091457722e

Provenance: formalization of a published result. Source: arXiv:2608.03102, §III.2, Eq. (20)

For a tripartition (A, B, C) and subspace L, the extractable GHZ content is g = N - dim((L ∩ V_{A^c}) + (L ∩ V_{B^c}) + (L ∩ V_{C^c})).
-/

/-- The extractable GHZ content g = N - dim(∑_D (L ∩ V_{D^c})). -/
noncomputable def extractable_ghz_content (p N : ℕ) [Fact p.Prime]
    (L : Submodule (ZMod p) ((Fin N → ZMod p) × (Fin N → ZMod p))) (A B C : Finset (Fin N)) : ℕ := N - Module.finrank (ZMod p) ↥((L ⊓ supported_subspace p N Aᶜ) ⊔
    (L ⊓ supported_subspace p N Bᶜ) ⊔ (L ⊓ supported_subspace p N Cᶜ))

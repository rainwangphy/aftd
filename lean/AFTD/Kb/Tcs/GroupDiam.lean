import AFTD.Prelude

/-!
# group_diam

Topic: graphs   Node: 521c67cb995e

Provenance: formalization of a published result. Source: arXiv:2612.47020 Sec. 1

The worst-case extended Cayley diameter of a group G, defined in ℕ∞ as the supremum of the extended diameters of its undirected Cayley graphs over all generating sets X.
-/

open scoped Pointwise in
/-- The worst-case extended Cayley diameter of a group `G`, defined in `ℕ∞` as the supremum of `ediam(Cay(G, X))` over all generating sets `X`. -/
noncomputable def group_diam (G : Type*) [Group G] : ℕ∞ := ⨆ (X : Set G) (_hX : Subgroup.closure X = ⊤), (SimpleGraph.mulCayley (X ∪ X⁻¹)).ediam

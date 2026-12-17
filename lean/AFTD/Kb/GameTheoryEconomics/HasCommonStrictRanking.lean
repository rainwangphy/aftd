import AFTD.Prelude

/-!
# has_common_strict_ranking

Topic: fair_division   Node: 0522ed683e9d

Provenance: original. Related work: arXiv:1909.07650 Multiple Birds with One Stone: Beating 1/2 for EFX and GMMS via Envy-Cycles

An additive valuation profile u mapping an arbitrary agent type to goods Fin m has a common strict ranking if for every agent i, u i is injective, and for all agents i and j and all goods g and g' in Fin m, u i g < u i g' holds if and only if u j g < u j g'.
-/

/-- An additive valuation profile has a common strict ranking if all agents have injective valuation functions that agree on the strict order of every pair of goods. -/
def has_common_strict_ranking {ι : Type*} {m : ℕ} (u : ι → Fin m → ℝ) : Prop := (∀ i, Function.Injective (u i)) ∧ ∀ (i j : ι) (g g' : Fin m), u i g < u i g' ↔ u j g < u j g'

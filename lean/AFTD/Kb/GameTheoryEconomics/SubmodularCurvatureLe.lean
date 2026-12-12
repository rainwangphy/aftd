import AFTD.Prelude

/-!
# submodular_curvature_le

Topic: fair_division   Node: 31b65facac1e

Provenance: formalization of a published result. Source: Conforti and Cornuejols 1984

A set function v on subsets of Fin m has total curvature at most κ if for every good g, the marginal contribution of g to the grand bundle is at least (1 - κ) times the value of the singleton {g}.
-/

/-- A valuation on Fin m has total curvature at most κ if for all goods g, (1 - κ) * v({g}) ≤ v(M) - v(M \ {g}). -/
def submodular_curvature_le {m : ℕ} (v : Finset (Fin m) → ℝ) (κ : ℝ) : Prop := ∀ g : Fin m, (1 - κ) * v {g} ≤ v Finset.univ - v (Finset.univ \ {g})

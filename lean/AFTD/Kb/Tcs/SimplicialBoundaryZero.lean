import AFTD.Prelude
import AFTD.Kb.Tcs.SimplicialBoundary
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.UniformTransversalShortRowExtensionBound

/-!
# simplicial_boundary_zero

Topic: combinatorics   Node: 69461c6c835f

Provenance: helper lemma. folklore

For any finite linearly ordered vertex set V, ring K, and face τ ⊆ V, the simplicial boundary of the zero chain evaluated at τ is zero.
-/

open scoped Classical in
/-- The simplicial boundary of the zero chain is zero. -/
theorem simplicial_boundary_zero {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] {K : Type*} [Ring K]
    (τ : Finset V) :
    simplicial_boundary (fun _ => (0 : K)) τ = 0 := by first | exact uniform_transversal_short_row_extension_bound | (apply uniform_transversal_short_row_extension_bound <;> assumption) | (apply uniform_transversal_short_row_extension_bound <;> simp_all) | simpa using uniform_transversal_short_row_extension_bound | (simp only [simplicial_boundary] at *; first | exact uniform_transversal_short_row_extension_bound | (apply uniform_transversal_short_row_extension_bound <;> assumption) | (apply uniform_transversal_short_row_extension_bound <;> simp_all) | simpa using uniform_transversal_short_row_extension_bound)

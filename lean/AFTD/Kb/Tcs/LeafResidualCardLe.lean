import AFTD.Prelude
import AFTD.Kb.Tcs.PoissonLeafCoreObjective

/-!
# leaf_residual_card_le

Topic: combinatorics   Node: a66f714e4f0a

Provenance: helper lemma. Finite independent marking reduction for arXiv:2612.00371v1, Conjecture 8.2.

Residualizing a family whose rows have size at most s preserves that row-size bound.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
open Finset TransversalLeaf
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem leaf_residual_card_le (s : ℕ) (F : Finset (Finset V)) (B Q : Finset V)
    (hF : ∀ E ∈ F, E.card ≤ s) :
    ∀ E ∈ TransversalLeaf.residual F B Q, E.card ≤ s := by
  classical
  intro E hE
  simp only [TransversalLeaf.residual, Finset.mem_image, Finset.mem_filter] at hE
  obtain ⟨E₀, ⟨hE₀, _⟩, rfl⟩ := hE
  exact (Finset.card_le_card Finset.sdiff_subset).trans (hF E₀ hE₀)

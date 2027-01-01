import AFTD.Prelude
import AFTD.Kb.Tcs.EdgesNest
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# QueueLayout

Topic: graphs   Node: 356f78e76cfe

Provenance: formalization of a published result. Source: arXiv:2612.47359 Section 1

A k-queue layout of a graph G consists of a linear order on the vertices and an edge assignment to at most k queues such that no two edges in the same queue nest.
-/

/-- A k-queue layout of a simple graph G consists of a linear order on V and an edge assignment to Fin k such that no two edges in the same queue nest. -/
structure QueueLayout {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  order : LinearOrder V
  queue : G.edgeSet → Fin k
  no_nesting : ∀ (u₁ v₁ u₂ v₂ : V) (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
    have _ : LinearOrder V := order
    u₁ < v₁ → u₂ < v₂ →
    queue ⟨s(u₁, v₁), by rw [G.mem_edgeSet]; exact h₁⟩ =
    queue ⟨s(u₂, v₂), by rw [G.mem_edgeSet]; exact h₂⟩ →
    ¬ edges_nest u₁ v₁ u₂ v₂

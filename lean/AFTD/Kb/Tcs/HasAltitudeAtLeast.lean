import AFTD.Prelude
import AFTD.Kb.Tcs.HasIncreasingPath

/-!
# hasAltitudeAtLeast

Topic: graphs   Node: d6420f225153

Provenance: formalization of a published result. Source: arXiv:2612.43876 Sec. 1

A finite graph G has altitude at least k, denoted f(G) ≥ k, if every bijection σ from E(G) to {1, ..., |E(G)|} admits an increasing simple path of length k.
-/

/-- A graph G has altitude at least k if every edge-ordering contains an increasing path of length k. -/
def hasAltitudeAtLeast {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] (k : ℕ) : Prop :=
  ∀ (σ : G.edgeSet ≃ Fin (Fintype.card G.edgeSet)), hasIncreasingPath G σ k

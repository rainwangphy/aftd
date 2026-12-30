import AFTD.Prelude
import AFTD.Kb.Tcs.HasIncreasingPath

/-!
# hasAltitudeAtMost

Topic: graphs   Node: 2f112ba10a79

Provenance: formalization of a published result. Source: arXiv:2612.43876 Sec. 1

For a simple graph G with a finite edge set, G has altitude at most k if there exists an equivalence σ : G.edgeSet ≃ Fin (Fintype.card G.edgeSet) such that G has no increasing path of length k + 1 under σ.
-/

/-- A graph G has altitude at most k if some edge-ordering contains no increasing path of length k + 1. -/
def hasAltitudeAtMost {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] (k : ℕ) : Prop :=
  ∃ (σ : G.edgeSet ≃ Fin (Fintype.card G.edgeSet)), ¬ hasIncreasingPath G σ (k + 1)

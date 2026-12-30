import AFTD.Prelude
import AFTD.Kb.Tcs.IsIncreasingWalk

/-!
# hasIncreasingPath

Topic: graphs   Node: a2ba81442fe6

Provenance: formalization of a published result. Source: arXiv:2612.43876 Sec. 1

A graph G with edge labeling σ has an increasing path of length k if there exists a simple path in G of length k whose edge labels under σ strictly increase.
-/

/-- A graph G with edge labeling σ contains an increasing path of length k. -/
def hasIncreasingPath {V : Type*} {α : Type*} [LT α] (G : SimpleGraph V)
    (σ : G.edgeSet → α) (k : ℕ) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = k ∧ isIncreasingWalk σ p

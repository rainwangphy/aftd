import AFTD.Prelude
import AFTD.Kb.Tcs.PortLabelling
import AFTD.Kb.Tcs.RendezvousAlgorithm
import AFTD.Kb.Tcs.AgentTrajectory

/-!
# RendezvousWithin

Topic: distributed   Node: 6bee4394b4a4

Provenance: formalization of a published result. Source: arXiv:2611.37095, Section 1.2

Deterministic rendezvous succeeds within T rounds on an implicit graph G with port labelling L and algorithm A from starting nodes u₀ and v₀ with labels ℓ₁ and ℓ₂ if there exists a round t ≤ T at which the positions of the two agents coincide: (agentTrajectory L A ℓ₁ u₀ t).1 = (agentTrajectory L A ℓ₂ v₀ t).1.
-/

/-- Predicate that two mobile agents meet at or before round T. -/
def RendezvousWithin {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (L : PortLabelling G) (A : RendezvousAlgorithm)
    (ℓ₁ ℓ₂ : ℕ) (u₀ v₀ : V) (T : ℕ) : Prop := ∃ t ≤ T, (agentTrajectory L A ℓ₁ u₀ t).1 = (agentTrajectory L A ℓ₂ v₀ t).1

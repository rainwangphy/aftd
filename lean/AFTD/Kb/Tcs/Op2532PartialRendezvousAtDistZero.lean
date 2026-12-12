import AFTD.Prelude
import AFTD.Kb.Tcs.PortLabelling
import AFTD.Kb.Tcs.RendezvousAlgorithm
import AFTD.Kb.Tcs.RendezvousWithin
import AFTD.Kb.Tcs.AgentTrajectory

/-!
# op_2532_partial_rendezvous_at_dist_zero

Topic: distributed   Node: 508fca05da23

Provenance: helper lemma. arXiv:2611.37095 Section 1.2

For any deterministic rendezvous algorithm A and labels ℓ₁, ℓ₂, if two agents start at the same node u₀ (initial distance 0) in an implicit graph G with port labelling L, rendezvous succeeds within 0 rounds.
-/

/-- Agents starting at identical nodes meet immediately at round 0. -/
theorem op_2532_partial_rendezvous_at_dist_zero
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (L : PortLabelling G) (A : RendezvousAlgorithm) (ℓ₁ ℓ₂ : ℕ) (u₀ : V) :
    RendezvousWithin L A ℓ₁ ℓ₂ u₀ u₀ 0 := by
  refine ⟨0, le_refl 0, ?_⟩
  simp [agentTrajectory]

import AFTD.Prelude
import AFTD.Kb.Tcs.PortLabelling
import AFTD.Kb.Tcs.RendezvousAlgorithm

/-!
# agentTrajectory

Topic: distributed   Node: ab893029781a

Provenance: formalization of a published result. Source: arXiv:2611.37095, Section 1.2 and Section 2

Given an implicit finite simple graph G, a port labelling L, a rendezvous algorithm A, an agent label, and an initial node u₀, agentTrajectory recursively computes the agent's state (current vertex and observation history) at each round t : ℕ. At round 0, the agent is at u₀ with history [(G.degree u₀, none)]. At round t + 1, let (u, hist) be the state at round t; if A label hist outputs some p with p < G.degree u, the agent moves to neighbor v = (L u).symm ⟨p, h⟩ with incoming port q and prepends (G.degree v.val, some q.val) to hist; otherwise it stays at u and prepends (G.degree u, none) to hist, storing observations in reverse-chronological order.
-/

/-- Synchronous execution trajectory of a deterministic mobile agent in a port-labelled graph. -/
def agentTrajectory {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (L : PortLabelling G) (A : RendezvousAlgorithm) (label : ℕ) (u₀ : V) :
    ℕ → V × List (ℕ × Option ℕ)
| 0 => (u₀, [(G.degree u₀, none)])
| t + 1 =>
  let (u, hist) := agentTrajectory L A label u₀ t
  match A label hist with
  | none => (u, (G.degree u, none) :: hist)
  | some p =>
    if h : p < G.degree u then
      let v := (L u).symm ⟨p, h⟩
      let q := L v.val ⟨u, G.adj_symm v.property⟩
      (v.val, (G.degree v.val, some q.val) :: hist)
    else
      (u, (G.degree u, none) :: hist)

import AFTD.Prelude
import AFTD.Kb.Tcs.GossipSchedule
import AFTD.Kb.Tcs.GossipKnowledge

/-!
# gossip_completes

Topic: distributed   Node: d1e7f5c1e1f7

Provenance: formalization of a published result. Source: arXiv:2612.44551 Section 2.1

A gossip schedule S completes in T rounds if after round T every terminal v in V has learned the initial item of every terminal in V (that is, gossip_knowledge S T v = Finset.univ).
-/

/-- Predicate asserting that gossip completes in T rounds: every terminal learns all items. -/
def gossip_completes {V : Type*} [Fintype V] [DecidableEq V] {T : ℕ}
    (S : GossipSchedule V T) : Prop := ∀ v : V, gossip_knowledge S T v = Finset.univ

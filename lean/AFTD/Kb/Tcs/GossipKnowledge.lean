import AFTD.Prelude
import AFTD.Kb.Tcs.GossipSchedule

/-!
# gossip_knowledge

Topic: distributed   Node: 72ee953f7c21

Provenance: formalization of a published result. Source: arXiv:2612.44551 Section 2.1

The set of terminals whose initial items are known to vertex v after t rounds in a gossip schedule S on a finite set V. At round 0 each vertex knows only its own initial item {v}; at round t' + 1 (for t' < T), v knows its items from round t' together with all items known at round t' to its partner in S.calls ⟨t', h⟩.
-/

/-- The set of terminals whose initial items are known to vertex v after t rounds in schedule S. -/
noncomputable def gossip_knowledge {V : Type*} [Fintype V] [DecidableEq V] {T : ℕ}
    (S : GossipSchedule V T) (t : ℕ) (v : V) : Finset V := open Classical in
  match t with
  | 0 => {v}
  | t' + 1 =>
    if h : t' < T then
      gossip_knowledge S t' v ∪
        ((S.calls ⟨t', h⟩).neighborFinset v).biUnion (gossip_knowledge S t')
    else gossip_knowledge S t' v

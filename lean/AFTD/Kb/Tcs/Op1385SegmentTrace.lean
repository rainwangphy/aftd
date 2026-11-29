import AFTD.Prelude
import AFTD.Kb.Tcs.Enc1385Game
import AFTD.Kb.Tcs.TreeGameEdge
import AFTD.Kb.Tcs.PrioritizedBorelGame

/-!
# Op1385SegmentTrace

Topic: automata   Node: e70f4448a8c9

Provenance: helper lemma. arXiv:2611.10136, Conjecture 19 and Proposition 27. Strategy compression for OP-1385.

Encoded public bits of a finite original segment starting at a specified position and traversing only legal, unmarked edges.
-/

inductive Op1385SegmentTrace {Q : Type} [Fintype Q] (G : PrioritizedBorelGame Q 3)
    (cut : TreeGameEdge Q 3 → Prop) (u : List Bool) (p : Q) :
    List Bool → Q → List Bool → Prop where
  | root : Op1385SegmentTrace G cut u p u p []
  | step {w} (e : TreeGameEdge Q 3) (h : Op1385SegmentTrace G cut u p e.source_node e.source_state w)
      (he : e ∈ G.edges) (hc : ¬cut e) : Op1385SegmentTrace G cut u p
        (e.source_node ++ [e.dir]) e.target_state (w ++ enc1385Block e)

import AFTD.Prelude
import AFTD.Kb.Tcs.QueueLayout

/-!
# HasQueueLayout

Topic: graphs   Node: 5792ef712b2a

Provenance: formalization of a published result. Source: arXiv:2612.47359 Section 1

A graph G has queue-number at most k if it admits a k-queue layout.
-/

/-- A graph G has queue-number at most k if it admits a k-queue layout. -/
def HasQueueLayout {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop := Nonempty (QueueLayout G k)

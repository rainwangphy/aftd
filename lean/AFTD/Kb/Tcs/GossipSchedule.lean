import AFTD.Prelude

/-!
# GossipSchedule

Topic: distributed   Node: 21ba50b9e8fc

Provenance: formalization of a published result. Source: arXiv:2612.44551 Section 2.1

A T-round gossip schedule on a finite type of terminals V, specifying for each round t : Fin T a simple graph calls t whose edges form a matching (every vertex has degree at most 1).
-/

/-- A T-round gossip schedule on a finite type of terminals V, where calls in each round form a matching. -/
structure GossipSchedule (V : Type*) [Fintype V] (T : ℕ) where
  calls : Fin T → SimpleGraph V
  is_matching : ∀ (t : Fin T) ⦃u v w : V⦄, (calls t).Adj u v → (calls t).Adj u w → v = w

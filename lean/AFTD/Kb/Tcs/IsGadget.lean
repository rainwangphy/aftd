import AFTD.Prelude

/-!
# IsGadget

Topic: graphs   Node: c373788a19ab

Provenance: formalization of a published result. Source: arXiv:2612.17153, Definition 3.1

For a natural number d, a finite simple graph H on vertex type W with decidable adjacency, and an embedding p : Fin d ↪ W, IsGadget H d p asserts that H is connected, H.degree (p i) = d - 1 for all i : Fin d, and H.degree w = d for all w : W not in the image of p.
-/

/-- A connected simple graph H with d port vertices of degree d - 1 and all other vertices of degree d. -/
def IsGadget {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (d : ℕ) (p : Fin d ↪ W) : Prop :=
  H.Connected ∧ (∀ i : Fin d, H.degree (p i) = d - 1) ∧ (∀ w : W, (∀ i : Fin d, p i ≠ w) → H.degree w = d)

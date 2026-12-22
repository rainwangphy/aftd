import AFTD.Prelude

/-!
# condorcet_rank_area_superset

Topic: social_choice   Node: a657dd95812d

Provenance: helper lemma. OP-4157, IN-2563. Ordered response and rank tail reduction motivated by the acyclic cover formulation of Condorcet opposition. Related election question in https://hexagonmath.org/pdf/2611.00898v1. This lemma provides no election unconditionally.

For increasing discretely convex area B, the cost B of the size of U minus B of the size of its intersection with a fixed event E can only increase under enlarging U to T.
-/

open Finset
set_option maxHeartbeats 2000000

theorem condorcet_rank_area_superset
    (B : ℕ → ℕ) (hm : Monotone B)
    (hc : ∀ i j t : ℕ, i ≤ j → B (i+t) + B j ≤ B i + B (j+t))
    {V : Type} [DecidableEq V] {U T : Finset V} (E : Finset V) (h : U ⊆ T) :
    B U.card + B (T ∩ E).card ≤ B T.card + B (U ∩ E).card := by
  have le := card_le_card h
  have lc := card_le_card (union_subset_union h (show E ⊆ E from Subset.refl _))
  have h1 := card_union_add_card_inter U E
  have h2 := card_union_add_card_inter T E
  have step := hc (U ∩ E).card U.card (T.card-U.card) (card_le_card inter_subset_left)
  rw [show U.card + (T.card-U.card) = T.card by omega] at step
  have := hm (show (T ∩ E).card ≤ (U ∩ E).card + (T.card-U.card) by omega)
  omega

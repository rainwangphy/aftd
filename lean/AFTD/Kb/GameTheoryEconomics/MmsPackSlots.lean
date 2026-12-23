import AFTD.Prelude

/-!
# mms_pack_slots

Topic: fair_division   Node: a7eca8f9fb8a

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

A list of requests for disjoint winning bundles inside a finite pool M. Each request names a type and a flag. A true flag also requires the bundle to avoid a specified set U.
-/

def mms_pack_slots {α ι : Type} [DecidableEq α] (W : ι → Finset α → Prop)
    (U : Finset α) : Finset α → List (ι × Bool) → Prop
  | _, [] => True
  | M, (i,b) :: L => ∃ S ⊆ M, W i S ∧ (b = true → Disjoint S U) ∧ mms_pack_slots W U (M \ S) L

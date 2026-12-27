import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# injective_word_same_relative_order

Topic: combinatorics   Node: fca4ad2b79b4

Provenance: formalization of a published result. Source: arXiv:2612.40442 Section 1

Two lists u and v over linearly ordered types have the same relative order if they have the same length and for all indices i and j, u[i] < u[j] if and only if v[i] < v[j].
-/

/-- Two lists over linearly ordered types have the same relative order if their corresponding entries preserve strict inequality. -/
def injective_word_same_relative_order {α β : Type*} [LinearOrder α] [LinearOrder β]
    (u : List α) (v : List β) : Prop :=
  ∃ h : u.length = v.length,
    ∀ (i j : Fin u.length), u.get i < u.get j ↔ v.get (i.cast h) < v.get (j.cast h)

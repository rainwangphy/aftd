import AFTD.Prelude
import AFTD.Kb.Tcs.BruhatLe

/-!
# is_boolean_bruhat_interval

Topic: combinatorics   Node: b4a4c7f843ce

Provenance: formalization of a published result. Source: arXiv:2612.04841 Sec 1 & 2.3

A Bruhat interval [u, v] in Equiv.Perm (Fin n) is Boolean of dimension d if there is an order isomorphism between the interval [u, v] and the Boolean lattice Finset (Fin d) ordered by inclusion.
-/

/-- A Bruhat interval [u, v] is Boolean of dimension d if it is order-isomorphic to the powerset of a d-element set. -/
def is_boolean_bruhat_interval {n : ℕ} (u v : Equiv.Perm (Fin n)) (d : ℕ) : Prop :=
  ∃ (f : { w : Equiv.Perm (Fin n) // bruhat_le u w ∧ bruhat_le w v } → Finset (Fin d)),
    Function.Bijective f ∧
    ∀ (x y : { w : Equiv.Perm (Fin n) // bruhat_le u w ∧ bruhat_le w v }),
      f x ⊆ f y ↔ bruhat_le x.1 y.1

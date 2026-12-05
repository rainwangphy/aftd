import AFTD.Prelude
import AFTD.Kb.Tcs.MyhillNerodeIndex

/-!
# myhill_nerode_index_pos_of_regular

Topic: automata   Node: b4aec28cf6f8

Provenance: helper lemma. arXiv:2612.05989 Sec. 2

For any regular language L, its Myhill-Nerode index is at least 1.
-/

/-- Every regular language has at least one left quotient, so its Myhill-Nerode index is positive. -/
theorem myhill_nerode_index_pos_of_regular {α : Type*} {L : Language α} (hL : L.IsRegular) : 1 ≤ myhill_nerode_index L := by
  unfold myhill_nerode_index
  have hfin : (Set.range L.leftQuotient).Finite := hL.finite_range_leftQuotient
  have : Finite ↑(Set.range L.leftQuotient) := hfin.to_subtype
  have : Nonempty ↑(Set.range L.leftQuotient) :=
    (Set.range_nonempty L.leftQuotient).to_subtype
  exact Nat.card_pos

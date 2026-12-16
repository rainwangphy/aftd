import AFTD.Prelude
import AFTD.Kb.Tcs.IsB3Set

/-!
# is_b3_set_singleton

Topic: combinatorics   Node: 3375dbb7eedb

Provenance: helper lemma. folklore

Any singleton subset of an additive commutative monoid is a B_3 set.
-/

/-- Any singleton set is a B_3 set. -/
theorem is_b3_set_singleton {G : Type*} [AddCommMonoid G] (a : G) : is_b3_set ({a} : Set G) := by
  intro s t hs ht hs3 ht3 hsum
  have hs' : s = Multiset.replicate 3 a := by
    rw [← hs3]
    exact Multiset.eq_replicate_card.mpr (fun x hx => by simpa using hs x hx)
  have ht' : t = Multiset.replicate 3 a := by
    rw [← ht3]
    exact Multiset.eq_replicate_card.mpr (fun x hx => by simpa using ht x hx)
  rw [hs', ht']

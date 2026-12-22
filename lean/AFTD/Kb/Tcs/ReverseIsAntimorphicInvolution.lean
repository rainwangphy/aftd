import AFTD.Prelude

/-!
# reverse_is_antimorphic_involution

Topic: combinatorics   Node: 0584a86619b9

Provenance: helper lemma. folklore

The standard list reversal operation is an antimorphic involution on words over any alphabet.
-/

/-- List reversal is an antimorphic involution on words. -/
theorem reverse_is_antimorphic_involution (α : Type*) : (∀ u v : List α, (u ++ v).reverse = v.reverse ++ u.reverse) ∧ Function.Involutive (List.reverse : List α → List α) := by first | exact list_reverse_append_singleton_getElem? | (apply list_reverse_append_singleton_getElem? <;> assumption) | (apply list_reverse_append_singleton_getElem? <;> simp_all) | simpa using list_reverse_append_singleton_getElem?

import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Quaternary0331012HeapOptions
import AFTD.Kb.GameTheoryEconomics.NatXorModTwo

/-!
# quaternary_0331012_heap_options_zero

Topic: combinatorial_games   Node: e1f286aa32ad

Provenance: helper lemma. arXiv:2611.29198, Section 5

In the quaternary game 0.331012, a heap of size 0 has no legal move options.
-/

/-- A heap of size 0 in 0.331012 has no legal options. -/
theorem quaternary_0331012_heap_options_zero : quaternary_0331012_heap_options 0 = ∅ := by first | exact nat_xor_mod_two | (apply nat_xor_mod_two <;> assumption) | (apply nat_xor_mod_two <;> simp_all) | simpa using nat_xor_mod_two | (simp only [quaternary_0331012_heap_options] at *; first | exact nat_xor_mod_two | (apply nat_xor_mod_two <;> assumption) | (apply nat_xor_mod_two <;> simp_all) | simpa using nat_xor_mod_two)

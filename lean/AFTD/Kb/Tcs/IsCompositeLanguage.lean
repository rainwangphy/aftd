import AFTD.Prelude
import AFTD.Kb.Tcs.IsLanguageDecomposition

/-!
# is_composite_language

Topic: automata   Node: bf9a00bbad2c

Provenance: formalization of a published result. Source: arXiv:2612.05989 Definition 1

A language L is composite if L is regular and there exists a finite set of languages S such that is_language_decomposition L S holds.
-/

/-- A regular language is composite if it can be decomposed into regular languages of smaller index. -/
def is_composite_language {α : Type*} (L : Language α) : Prop := L.IsRegular ∧ ∃ S : Finset (Language α), is_language_decomposition L S

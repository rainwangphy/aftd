import AFTD.Prelude
import AFTD.Kb.Tcs.IsLanguageDecomposition

/-!
# language_width

Topic: automata   Node: 6d7f97e971bf

Provenance: formalization of a published result. Source: arXiv:2612.05989 Definition 2

The width of a language L is the infimum in ℕ (sInf) of the set of cardinalities S.card of finite sets S of languages such that is_language_decomposition L S holds.
-/

/-- The width of a composite regular language is the minimum size of a valid decomposition. -/
noncomputable def language_width {α : Type*} (L : Language α) : ℕ := sInf { t : ℕ | ∃ S : Finset (Language α), S.card = t ∧ is_language_decomposition L S }

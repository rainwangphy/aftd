import AFTD.Prelude
import AFTD.Kb.Tcs.PermPatternAvoids

/-!
# perm_av_count

Topic: combinatorics   Node: 84cc2bdc2ee8

Provenance: formalization of a published result. Source: arXiv:2612.26975

The number of permutations of Fin n that avoid a given pattern p of Fin k, defined as the cardinality of the finset of all permutations in Equiv.Perm (Fin n) satisfying perm_pattern_avoids.
-/

open scoped Classical in
/-- The number of permutations of Fin n avoiding a pattern p of Fin k. -/
noncomputable def perm_av_count {k : ℕ} (p : Equiv.Perm (Fin k)) (n : ℕ) : ℕ := (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => perm_pattern_avoids σ p)).card

import AFTD.Prelude
import AFTD.Kb.Tcs.PermPatternContains

/-!
# perm_pattern_avoids

Topic: combinatorics   Node: 1229502d6278

Provenance: formalization of a published result. Source: arXiv:2612.26975

A permutation σ of Fin n avoids a pattern p of Fin k if σ does not contain the pattern p.
-/

/-- A permutation σ of Fin n avoids pattern p of Fin k if it does not contain p. -/
def perm_pattern_avoids {k n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Equiv.Perm (Fin k)) : Prop := ¬ perm_pattern_contains σ p

import AFTD.Prelude
import AFTD.Kb.Tcs.DtDepth

/-!
# is_evasive

Topic: complexity_basics   Node: 2aa04ff9e104

Provenance: formalization of a published result. Source: arXiv:2612.04325, Sec. 2

A total Boolean function f on n variables is evasive if its deterministic decision tree depth equals n, meaning no deterministic decision tree of depth strictly less than n computes f.
-/

/-- A total Boolean function f on n variables is evasive if its deterministic decision tree depth D(f) equals n. -/
def is_evasive {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop := dtDepth f = n

import AFTD.Prelude

/-!
# MRFA

Topic: automata   Node: 489f25bd137c

Provenance: formalization of a published result. Source: arXiv:2612.36610 Definition 1

A structure MRFA parameterized by alphabet type α and state type P, consisting of: p0 : Finset P, a finite set of initial states; step : α → P → Option P, a partial transition function; accept : Finset P, a finite set of accepting states; and step_injective : the condition that for every symbol a : α and states p1 p2 p' : P, if step a p1 = some p' and step a p2 = some p', then p1 = p2 (injectivity restricted to defined transitions).
-/

/-- One-way reversible finite automaton with multiple initial states (MRFA). -/
structure MRFA (α : Type*) (P : Type*) where
  p0 : Finset P
  step : α → P → Option P
  accept : Finset P
  step_injective : ∀ (a : α) (p1 p2 p' : P), step a p1 = some p' → step a p2 = some p' → p1 = p2

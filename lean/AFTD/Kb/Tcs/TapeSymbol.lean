import AFTD.Prelude

/-!
# TapeSymbol

Topic: automata   Node: 2034ea4d0ef9

Provenance: formalization of a published result. Source: arXiv:2612.36610 Definition 2

The type of tape symbols for a two-way finite automaton over an alphabet consists of the left end-marker, ordinary alphabet symbols, and the right end-marker.
-/

/-- Tape symbols for a two-way finite automaton: left end-marker, alphabet symbols, and right end-marker. -/
inductive TapeSymbol (α : Type*) | leftMarker : TapeSymbol α
  | symbol (a : α) : TapeSymbol α
  | rightMarker : TapeSymbol α

import AFTD.Prelude

/-!
# breve_A

Topic: automata   Node: a35729386dbf

Provenance: formalization of a published result. Source: arXiv:2612.05989 Definition 56

For each natural number m, breve_A m is the DFA of type DFA (Fin 2) (Fin (4 * m + 7)) with start state 0, accepting states {s | s.val ≠ 4 * m + 6}, and transition function mapping (s, sym) as follows: if s.val = 0, then 2 if sym = 0 else 1; if s.val = 1, then 2 if sym = 0 else 3; if s.val < 4 * m + 6, then s.val + 1 if sym = 0 else (s.val + 4 if (s.val - 2) % 4 = 0 else s.val + 1); and if s.val ≥ 4 * m + 6, then 4 * m + 6 for all sym.
-/

/-- The minimal acyclic DFA on 4m + 7 states over alphabet Fin 2 (Definition 56). -/
def breve_A (m : ℕ) : DFA (Fin 2) (Fin (4 * m + 7)) where
  step := fun s sym =>
    if s.val = 0 then
      if sym = 0 then ⟨2, by omega⟩ else ⟨1, by omega⟩
    else if s.val = 1 then
      if sym = 0 then ⟨2, by omega⟩ else ⟨3, by omega⟩
    else if hlt : s.val < 4 * m + 6 then
      if sym = 0 then ⟨s.val + 1, by omega⟩
      else if hmod : (s.val - 2) % 4 = 0 then ⟨s.val + 4, by omega⟩
      else ⟨s.val + 1, by omega⟩
    else
      ⟨4 * m + 6, by omega⟩
  start := ⟨0, by omega⟩
  accept := {s | s.val ≠ 4 * m + 6}

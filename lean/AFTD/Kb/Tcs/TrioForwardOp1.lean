import AFTD.Prelude
import AFTD.Kb.Tcs.TrioDirectedTrace

/-!
# trio_forward_op1

Topic: combinatorics   Node: 0030f8bb1841

Provenance: formalization of a published result. Source: arXiv:2612.25518, Definition 2.2(2) with Lemma 2.3, existence in one orientation, using the projected runs.

For a list s of natural numbers there exist a natural number L, a letter function l : Fin L → Fin 3 and a position function p : Fin L → Fin 3 → ℕ such that trio_directed_trace s L l p holds. This tests just the given orientation.
-/

def trio_forward_op1 (s : List ℕ) : Prop := ∃ (L : ℕ) (l : Fin L → Fin 3) (p : Fin L → Fin 3 → ℕ),
    trio_directed_trace s L l p

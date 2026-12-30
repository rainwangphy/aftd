import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphDirectedCycleOn

/-!
# digraph_openly_disjoint_cycles_max

Topic: graphs   Node: 086e256d5bfc

Provenance: formalization of a published result. Source: scout/2612-43143-counterexamples-to-two-problems-of-lichiardopol-on-openly-d.md:94

The maximum size c_v(D) of a collection of openly disjoint directed cycles containing vertex v in digraph D.
-/

open scoped Classical in
/-- The maximum number c_v(D) of openly disjoint directed cycles through a vertex v in a digraph D. -/
noncomputable def digraph_openly_disjoint_cycles_max {V : Type} (D : Digraph V) (v : V) : ℕ := sSup { m : ℕ | ∃ C : Fin m → Finset V,
    (∀ i, digraph_directed_cycle_on D (C i)) ∧
    (∀ i, v ∈ C i) ∧
    (∀ i j, i ≠ j → C i ∩ C j = {v}) }

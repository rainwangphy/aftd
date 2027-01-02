import AFTD.Prelude

/-!
# book_pattern_orbit

Topic: graphs   Node: 22333c64e320

Provenance: formalization of a published result. Source: OP-4689, arXiv:2612.44632, Sections 7 and 9, Question 1. Equivalence in Section 7. Use pullbacks by cycle automorphisms to include all rotations and reflections.

For natural n and a set P of ordered pairs of elements of Sym2 (Fin n), define book_pattern_orbit P as the range, over graph isomorphisms g from the cycle graph on Fin n to itself, of the set of pairs (e,f) such that (Sym2.map g e, Sym2.map g f) belongs to P.
-/

def book_pattern_orbit {n : ℕ} (P : Set (Sym2 (Fin n) × Sym2 (Fin n))) :
    Set (Set (Sym2 (Fin n) × Sym2 (Fin n))) :=
  Set.range fun g : (SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n) =>
    {p | (Sym2.map g p.1, Sym2.map g p.2) ∈ P}

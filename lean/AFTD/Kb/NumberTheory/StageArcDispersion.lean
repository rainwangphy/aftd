import AFTD.Prelude
import AFTD.Kb.NumberTheory.CircularArcLengths

/-!
# stage_arc_dispersion

Topic: elementary_number_theory   Node: 956086f8836b

Provenance: formalization of a published result. Source: arXiv:2611.40197 Def. 3.1

For a natural number p, a residue r in ZMod p, and natural number h, the stage dispersion phi_{p,r}(h) is the sum of Nat.choose g 2 over the circular arc lengths g of the sorted representatives of {0, r, ..., (h-1)r} in ZMod p.
-/

/-- The stage dispersion phi_{p,r}(h) summing Nat.choose g 2 over circular arc lengths g of {0, r, ..., (h-1)r} in ZMod p. -/
def stage_arc_dispersion (p : ℕ) (r : ZMod p) (h : ℕ) : ℕ :=
  let pts : Finset ℕ := Finset.image (fun j : ℕ => ((j : ZMod p) * r).val) (Finset.range h)
  ((circular_arc_lengths p (pts.sort (· ≤ ·))).map (fun g => Nat.choose g 2)).sum

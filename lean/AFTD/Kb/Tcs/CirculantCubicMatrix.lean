import AFTD.Prelude
import AFTD.Kb.Tcs.CubicResidues

/-!
# circulant_cubic_matrix

Topic: information   Node: a37e5a3e9cb5

Provenance: original. Related work: arXiv:2612.19877 Section 2.1

For a natural number $p$ with $[NeZero p]$, the circulant adjacency matrix $A_1 \in \mathrm{Matrix}\,(\mathrm{ZMod}\,p)\,(\mathrm{ZMod}\,p)\,(\mathrm{ZMod}\,2)$ whose $(x, y)$-entry is $1$ if $y - x \in \mathtt{cubic\_residues}\,p$, and $0$ otherwise.
-/

/-- The circulant adjacency matrix A₁ whose (x, y)-entry is 1 if y - x is a cubic residue and 0 otherwise. -/
def circulant_cubic_matrix (p : ℕ) [NeZero p] : Matrix (ZMod p) (ZMod p) (ZMod 2) :=
  fun x y => if (y - x) ∈ cubic_residues p then 1 else 0

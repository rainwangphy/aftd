import AFTD.Prelude

/-!
# cubic_residues

Topic: information   Node: 26525b2d0c63

Provenance: original. Related work: arXiv:2612.19877 Section 2.1

For a natural number $p$ with $[NeZero p]$, the finite set ($\mathtt{Finset}\,(\mathrm{ZMod}\,p)$) of all elements $y \in \mathrm{ZMod}\,p$ such that $y \neq 0$ and there exists $x \in \mathrm{ZMod}\,p$ with $x^3 = y$.
-/

/-- The subgroup of non-zero cubic residues in ZMod p. -/
def cubic_residues (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.filter (fun y => y ≠ 0 ∧ ∃ x : ZMod p, x ^ 3 = y)

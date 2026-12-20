import AFTD.Prelude

/-!
# dyckArea

Topic: quantum_mechanics   Node: 114a71dc679d

Provenance: formalization of a published result. Source: arXiv:2609.09545, Fig. 1 caption

The area `dyckArea (p : DyckWord) : ℕ` of a Dyck word `p`, defined as the sum over indices `i ∈ Finset.range p.toList.length` of the height at index `i`, given by `(p.toList.take i).count DyckStep.U - (p.toList.take i).count DyckStep.D`.
-/

/-- The area under a Dyck path, given by the sum of intermediate heights. -/
def dyckArea (p : DyckWord) : ℕ :=
  ∑ i ∈ Finset.range p.toList.length,
    ((p.toList.take i).count DyckStep.U - (p.toList.take i).count DyckStep.D)

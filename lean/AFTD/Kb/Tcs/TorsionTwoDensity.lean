import AFTD.Prelude

/-!
# torsion_two_density

Topic: combinatorics   Node: f5ec2c16ef00

Provenance: formalization of a published result. Source: arXiv:2612.33544

The 2-torsion density of a finite abelian group G, defined as the proportion of elements x in G satisfying 2x = 0.
-/

/-- Proportion of elements in a finite abelian group G having order dividing 2. -/
def torsion_two_density (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] : ℚ :=
  ((Finset.filter (fun x : G => 2 • x = 0) Finset.univ).card : ℚ) / (Fintype.card G : ℚ)

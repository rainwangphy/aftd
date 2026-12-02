import AFTD.Prelude

/-!
# reflection_defect

Topic: combinatorics   Node: e54c84891215

Provenance: formalization of a published result. Source: arXiv:2611.38615 "Exact Completion of Locally Few-Distance Sets in Odd Regular Polygons", equation (1)

The reflection defect $\sigma_A(a)$ of a subset $A$ at center $a$ is the number of elements in $A \setminus (2a - A)$.
-/

/-- Reflection defect: cardinality of A \ (2a - A). -/
def reflection_defect {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) (a : G) : ℕ := (A \ A.image (fun x => (2 : ℕ) • a - x)).card

import AFTD.Prelude

/-!
# f3_defect

Topic: combinatorics   Node: 69214e758f67

Provenance: helper lemma. Auxiliary count for the rigidity argument for OP-4857, arXiv:2612.49715, Conjecture 1.1.

For S a finite point set in the ternary vector space and x a point, f3_defect S x counts the points y of S for which −(x+y) is outside S.
-/

/-- For S a finite point set in the ternary vector space and x a point, f3_defect S x counts the points y of S for which −(x+y) is outside S. -/
def f3_defect {n : ℕ} (S : Finset (Fin n → ZMod 3)) (x : Fin n → ZMod 3) : ℕ :=
  (S.filter (fun y => -(x+y) ∉ S)).card

import AFTD.Prelude

/-!
# serendipitous_poset_q

Topic: combinatorics   Node: 1df1c7e5acbb

Provenance: formalization of a published result. Source: arXiv:2612.29035 Section 2

The binary relation of the 23-element poset Q on `Fin 23`, defined as the reflexive-transitive closure on `Fin 23` of the relation holding when `x.val + 2 = y.val`, or (`x.val + 3 = y.val` and `x.val ∉ ({1, 5, 8, 9, 10, 11, 14, 18} : Finset ℕ)`), or (`x.val = 8` and `y.val = 13`), or (`x.val = 9` and `y.val = 14`).
-/

/-- The 23-element poset Q with small balance constant. -/
def serendipitous_poset_q (a b : Fin 23) : Prop := Relation.ReflTransGen (fun x y : Fin 23 =>
  (x.1 + 2 = y.1) ∨
  (x.1 + 3 = y.1 ∧ x.1 ∉ ({1, 5, 8, 9, 10, 11, 14, 18} : Finset ℕ)) ∨
  (x.1 = 8 ∧ y.1 = 13) ∨
  (x.1 = 9 ∧ y.1 = 14)) a b

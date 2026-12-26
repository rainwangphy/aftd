import AFTD.Prelude

/-!
# op1058_split

Topic: graphs   Node: 711916ccd09b

Provenance: helper lemma. Auxiliary graph for the counterexample to OP-1058, arXiv:2611.03956 Question 1.1.

A split graph with a clique indexed by pairs of elements of Fin 128 and an independent set of 16384 copies of each of the 128 labels. Each copy is adjacent to exactly the clique vertices whose pair contains its label.
-/

def op1058_split : SimpleGraph ((Fin 128 × Fin 128) ⊕ (Fin 128 × Fin 16384)) where
  Adj
    | .inl x, .inl y => x ≠ y
    | .inl x, .inr y => y.1 = x.1 ∨ y.1 = x.2
    | .inr y, .inl x => y.1 = x.1 ∨ y.1 = x.2
    | .inr _, .inr _ => False
  symm := by
    constructor
    intro x y
    cases x <;> cases y <;> simp_all [ne_comm]
  loopless := by
    constructor
    intro x
    cases x <;> simp

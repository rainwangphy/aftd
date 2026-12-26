import AFTD.Prelude

/-!
# op1058_sun

Topic: graphs   Node: 508997c52da9

Provenance: helper lemma. OP-1058, arXiv:2611.03956 Theorem 2.10, construction used in the counterexample to Question 1.1.

The three-sun graph on three pairs of vertices, with indices 0 to 2. False designates a center and true a leaf. Two vertices are adjacent if their indices differ and at least one is a center.
-/

def op1058_sun : SimpleGraph (Fin 3 × Bool) where
  Adj x y := x.1 ≠ y.1 ∧ (x.2 = false ∨ y.2 = false)
  symm := by
    constructor
    intro x y h
    exact ⟨Ne.symm h.1, h.2.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

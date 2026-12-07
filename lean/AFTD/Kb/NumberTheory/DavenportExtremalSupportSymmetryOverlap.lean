import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntSquareSymmetry

/-!
# davenport_extremal_support_symmetry_overlap

Topic: elementary_number_theory   Node: 9c8e21f30785

Provenance: helper lemma.

For 2≤q<2m and m≥2, two distinct square-symmetry images of the canonical three-point support meet in at most one point.
-/

theorem davenport_extremal_support_symmetry_overlap (m q : ℤ) (hm : 2 ≤ m) (hq : 2 ≤ q) (hqm : q < 2*m)
    (e₁ e₂ f₁ f₂ : ℤˣ) (sw tw : Bool) :
    let P : Finset (ℤ × ℤ) := {(m,m),(-m,m-1),(m-q,-m)}
    let A := P.image (int_square_symmetry e₁ e₂ sw)
    let B := P.image (int_square_symmetry f₁ f₂ tw)
    A = B ∨ (A ∩ B).card ≤ 1 := by
  rcases Int.units_eq_one_or e₁ with rfl | rfl <;>
  rcases Int.units_eq_one_or e₂ with rfl | rfl <;>
  rcases Int.units_eq_one_or f₁ with rfl | rfl <;>
  rcases Int.units_eq_one_or f₂ with rfl | rfl <;>
  cases sw <;> cases tw <;>
  simp only [int_square_symmetry, Bool.false_eq_true, ↓reduceIte,
    Int.reduceNeg, Units.val_one, Units.val_neg, one_mul, neg_mul, Finset.image_insert,
    Finset.image_singleton]
  all_goals first | exact Or.inl trivial | (right; simp [Finset.card_le_one]; omega)

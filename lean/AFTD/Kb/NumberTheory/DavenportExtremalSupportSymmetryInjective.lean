import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntSquareSymmetry

/-!
# davenport_extremal_support_symmetry_injective

Topic: elementary_number_theory   Node: f301bbaf4c30

Provenance: helper lemma.

For m≥2 and 2≤q<2m, the canonical extremal support determines the square symmetry that produced it.
-/

theorem davenport_extremal_support_symmetry_injective (m q : ℤ) (hm : 2 ≤ m) (hq : 2 ≤ q) (hqm : q < 2*m)
    (e₁ e₂ f₁ f₂ : ℤˣ) (sw tw : Bool) :
    let P : Finset (ℤ × ℤ) := {(m,m),(-m,m-1),(m-q,-m)}
    P.image (int_square_symmetry e₁ e₂ sw) = P.image (int_square_symmetry f₁ f₂ tw) →
    e₁=f₁ ∧ e₂=f₂ ∧ sw=tw := by
  dsimp only
  intro h
  have h₀ : int_square_symmetry e₁ e₂ sw (m,m) ∈
      ({(m,m),(-m,m-1),(m-q,-m)} : Finset (ℤ × ℤ)).image (int_square_symmetry f₁ f₂ tw) := by
    rw [← h]
    exact Finset.mem_image.mpr ⟨_, by simp, rfl⟩
  have h₁ : int_square_symmetry e₁ e₂ sw (-m,m-1) ∈
      ({(m,m),(-m,m-1),(m-q,-m)} : Finset (ℤ × ℤ)).image (int_square_symmetry f₁ f₂ tw) := by
    rw [← h]
    exact Finset.mem_image.mpr ⟨_, by simp, rfl⟩
  clear h
  rcases Int.units_eq_one_or e₁ with rfl | rfl <;>
  rcases Int.units_eq_one_or e₂ with rfl | rfl <;>
  rcases Int.units_eq_one_or f₁ with rfl | rfl <;>
  rcases Int.units_eq_one_or f₂ with rfl | rfl <;>
  cases sw <;> cases tw <;>
  simp only [int_square_symmetry, Bool.false_eq_true, ↓reduceIte,
    Int.reduceNeg, Units.val_one, Units.val_neg, one_mul, neg_mul, Finset.image_insert,
    Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at *
  all_goals first | (solve | simp) | omega

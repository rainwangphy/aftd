import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportExtremalSupportSymmetryOverlap
import AFTD.Kb.NumberTheory.IntSquareSymmetry

/-!
# davenport_extremal_triples_in_four_equal

Topic: elementary_number_theory   Node: 175e44c6e88d

Provenance: helper lemma.

Two extremal support images of size three contained in the same set of at most four vectors must be equal.
-/

theorem davenport_extremal_triples_in_four_equal (m q : ℤ) (hm : 2 ≤ m) (hq : 2 ≤ q) (hqm : q < 2*m)
    (e₁ e₂ f₁ f₂ : ℤˣ) (sw tw : Bool) (U : Finset (ℤ × ℤ))
    (hU : U.card ≤ 4) :
    let P : Finset (ℤ × ℤ) := {(m,m),(-m,m-1),(m-q,-m)}
    let A := P.image (int_square_symmetry e₁ e₂ sw)
    let B := P.image (int_square_symmetry f₁ f₂ tw)
    A.card = 3 → B.card = 3 → A ⊆ U → B ⊆ U → A = B := by
  dsimp only
  intro hA hB hAU hBU
  let P : Finset (ℤ × ℤ) := {(m,m),(-m,m-1),(m-q,-m)}
  let A := P.image (int_square_symmetry e₁ e₂ sw)
  let B := P.image (int_square_symmetry f₁ f₂ tw)
  change A.card = 3 at hA
  change B.card = 3 at hB
  change A ⊆ U at hAU
  change B ⊆ U at hBU
  change A = B
  have hu : (A ∪ B).card ≤ 4 := le_trans (Finset.card_le_card (Finset.union_subset hAU hBU)) hU
  have hi : 2 ≤ (A ∩ B).card := by
    have h := Finset.card_union_add_card_inter A B
    omega
  have hh := davenport_extremal_support_symmetry_overlap m q hm hq hqm e₁ e₂ f₁ f₂ sw tw
  change A = B ∨ (A ∩ B).card ≤ 1 at hh
  exact hh.resolve_right (by omega)

import AFTD.Prelude

/-!
# cube11_monochromatic_box_count

Topic: combinatorics   Node: 31e8e5b5f4a2

Provenance: formalization of a published result. Source: Alm and Miller, Constructive and computational methods for extremal and near-extremal box colorings, arXiv:2611.19635, Section 7.2, definition of m(11).

The number of monochromatic axis-parallel boxes of the 11 by 11 by 11 grid under the binary coloring f. Each box is counted once using its uniquely ordered pair of opposite corners, whose coordinates are strictly increasing in all three directions.
-/

def cube11_monochromatic_box_count (f : Fin 11 → Fin 11 → Fin 11 → Bool) : ℕ := (Finset.univ.filter (fun p : (Fin 11 × Fin 11 × Fin 11) × (Fin 11 × Fin 11 × Fin 11) =>
    let x₁ := p.1.1
    let y₁ := p.1.2.1
    let z₁ := p.1.2.2
    let x₂ := p.2.1
    let y₂ := p.2.2.1
    let z₂ := p.2.2.2
    x₁ < x₂ ∧ y₁ < y₂ ∧ z₁ < z₂ ∧
    f x₁ y₁ z₁ = f x₁ y₁ z₂ ∧
    f x₁ y₁ z₁ = f x₁ y₂ z₁ ∧
    f x₁ y₁ z₁ = f x₁ y₂ z₂ ∧
    f x₁ y₁ z₁ = f x₂ y₁ z₁ ∧
    f x₁ y₁ z₁ = f x₂ y₁ z₂ ∧
    f x₁ y₁ z₁ = f x₂ y₂ z₁ ∧
    f x₁ y₁ z₁ = f x₂ y₂ z₂)).card

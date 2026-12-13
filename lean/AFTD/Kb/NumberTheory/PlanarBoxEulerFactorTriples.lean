import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo

/-!
# planar_box_euler_factor_triples

Topic: elementary_number_theory   Node: 19c0fbdd32fc

Provenance: formalization of a published result. Source: arXiv:2610.16562

Given natural numbers m, a, and b, the finite set (Finset) of triples c = (u, v, w) in (Finset.range (2 * m + 2)) ×ˢ (Finset.range (2 * m + 2)) ×ˢ (Finset.range (2 * m + 2)) of natural numbers such that h = (u : ℤ) + (v : ℤ) + (w : ℤ) - 1 satisfies 1 ≤ h and h ≤ 2 * (m : ℤ) - (a : ℤ) * (b : ℤ), and the point P = ((u : ℤ) * m - (v : ℤ) * m + (w : ℤ) * (m - b), (u : ℤ) * m + (v : ℤ) * (m - a) - (w : ℤ) * m) lies in int_box_two m \ {(0, 0), (m, m), (-m, m - a), (m - b, -m)}.
-/

/-- The set of merger triples c = (u, v, w) in C(a, b). -/
noncomputable def planar_box_euler_factor_triples (m a b : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let A : ℤ × ℤ := ((m : ℤ), (m : ℤ))
  let B : ℤ × ℤ := (-(m : ℤ), (m : ℤ) - (a : ℤ))
  let C : ℤ × ℤ := ((m : ℤ) - (b : ℤ), -(m : ℤ))
  Finset.filter (fun ⟨u, v, w⟩ =>
    let h : ℤ := (u : ℤ) + (v : ℤ) + (w : ℤ) - 1
    let P : ℤ × ℤ := ((u : ℤ) * A.1 + (v : ℤ) * B.1 + (w : ℤ) * C.1,
                      (u : ℤ) * A.2 + (v : ℤ) * B.2 + (w : ℤ) * C.2)
    1 ≤ h ∧ h ≤ 2 * (m : ℤ) - (a : ℤ) * (b : ℤ) ∧
    P ∈ int_box_two m ∧ P ≠ (0, 0) ∧ P ≠ A ∧ P ≠ B ∧ P ≠ C)
    ((Finset.range (2 * m + 2)) ×ˢ (Finset.range (2 * m + 2)) ×ˢ (Finset.range (2 * m + 2)))

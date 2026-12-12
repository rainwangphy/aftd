import AFTD.Prelude

/-!
# planar_box_euler_triangles

Topic: elementary_number_theory   Node: 5ec2196858f7

Provenance: formalization of a published result. Source: arXiv:2610.16562

The set of pairs of positive integers (a, b) with 1 <= a <= b, ab < 2m, and gcd((a+b)m - ab, m(2m-b), m(2m-a)) = 1.
-/

/-- The admissible corner triangle parameter pairs (a, b) for radius m. -/
def planar_box_euler_triangles (m : ℕ) : Finset (ℕ × ℕ) :=
  Finset.filter (fun ⟨a, b⟩ =>
    1 ≤ a ∧ a ≤ b ∧ a * b < 2 * m ∧
    Nat.gcd ((a + b) * m - a * b) (Nat.gcd (m * (2 * m - b)) (m * (2 * m - a))) = 1)
    ((Finset.Icc 1 (2 * m)) ×ˢ (Finset.Icc 1 (2 * m)))

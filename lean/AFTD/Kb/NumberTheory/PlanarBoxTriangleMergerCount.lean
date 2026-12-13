import AFTD.Prelude
import AFTD.Kb.NumberTheory.PlanarBoxEulerFactorTriples

/-!
# planar_box_triangle_merger_count

Topic: elementary_number_theory   Node: 1a8864b17b58

Provenance: formalization of a published result. Source: arXiv:2610.16562

Given natural numbers m, a, b, s, and an integer d, planar_box_triangle_merger_count m a b d s is the cardinality (Set.ncard) of the set of functions k : (ℕ × ℕ × ℕ) → ℕ such that (∀ c, k c ≠ 0 → c ∈ T), (T.filter (fun c => k c ≠ 0)).card + 3 = s, and (∑ c ∈ T, (k c : ℤ) * ((c.1 : ℤ) + (c.2.1 : ℤ) + (c.2.2 : ℤ) - 1)) = d - (a : ℤ) * (b : ℤ), where T := planar_box_euler_factor_triples m a b.
-/

/-- The coefficient contribution to [x^d y^s] from the corner triangle (a, b). -/
noncomputable def planar_box_triangle_merger_count (m : ℕ) (a b : ℕ) (d : ℤ) (s : ℕ) : ℕ :=
  let T := planar_box_euler_factor_triples m a b
  Set.ncard { k : (ℕ × ℕ × ℕ) → ℕ |
    (∀ c, k c ≠ 0 → c ∈ T) ∧
    (T.filter (fun c => k c ≠ 0)).card + 3 = s ∧
    (∑ c ∈ T, (k c : ℤ) * ((c.1 : ℤ) + (c.2.1 : ℤ) + (c.2.2 : ℤ) - 1)) = d - (a : ℤ) * (b : ℤ) }

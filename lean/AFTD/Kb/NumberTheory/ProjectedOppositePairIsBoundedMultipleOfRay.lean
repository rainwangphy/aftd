import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# projected_opposite_pair_is_bounded_multiple_of_ray

Topic: elementary_number_theory   Node: ae6f5222145d

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1. This auxiliary step concerns sequences with no a priori support bound.

For integer vectors p,q in the square of natural radius m and any integer vector v, minus det(v,q) times p plus det(v,p) times q is an integer multiple of v with coefficient of magnitude at most 2m².
-/

theorem projected_opposite_pair_is_bounded_multiple_of_ray
    (m : ℕ) (v p q : ℤ × ℤ) (hp : p ∈ int_box_two m) (hq : q ∈ int_box_two m) :
    ∃ c : ℤ, |c| ≤ 2 * (m : ℤ)^2 ∧
      (-davenport_det v q) • p + davenport_det v p • q = c • v := by
  use -davenport_det p q
  constructor
  · simp only [int_box_two, Finset.mem_product, Finset.mem_Icc] at hp hq
    rcases hp with ⟨⟨hp1l, hp1r⟩, ⟨hp2l, hp2r⟩⟩
    rcases hq with ⟨⟨hq1l, hq1r⟩, ⟨hq2l, hq2r⟩⟩
    have hp1 : |p.1| ≤ (m : ℤ) := abs_le.mpr ⟨hp1l, hp1r⟩
    have hp2 : |p.2| ≤ (m : ℤ) := abs_le.mpr ⟨hp2l, hp2r⟩
    have hq1 : |q.1| ≤ (m : ℤ) := abs_le.mpr ⟨hq1l, hq1r⟩
    have hq2 : |q.2| ≤ (m : ℤ) := abs_le.mpr ⟨hq2l, hq2r⟩
    have hm : 0 ≤ (m : ℤ) := Nat.cast_nonneg m
    simp only [davenport_det, abs_neg]
    have h1 : |p.1 * q.2 - p.2 * q.1| ≤ |p.1 * q.2| + |p.2 * q.1| := abs_sub _ _
    have h2 : |p.1 * q.2| = |p.1| * |q.2| := abs_mul _ _
    have h3 : |p.2 * q.1| = |p.2| * |q.1| := abs_mul _ _
    have h4 : |p.1| * |q.2| ≤ (m : ℤ) * m := mul_le_mul hp1 hq2 (abs_nonneg _) hm
    have h5 : |p.2| * |q.1| ≤ (m : ℤ) * m := mul_le_mul hp2 hq1 (abs_nonneg _) hm
    nlinarith
  · ext <;> simp [davenport_det] <;> ring

import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# square_triangle_vertex_norm_from_doubled_area

Topic: elementary_number_theory   Node: 9849cb362247

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1. This auxiliary step concerns sequences with no a priori support bound.

For three integer sites a,b,c in a square of radius m, their doubled area is at most 2m² plus 4m times the sup norm of a.
-/

theorem square_triangle_vertex_norm_from_doubled_area
    (m : ℕ) (a b c : ℤ × ℤ) (ha : a ∈ int_box_two m)
    (hb : b ∈ int_box_two m) (hc : c ∈ int_box_two m) :
    |davenport_det (b-a) (c-a)| ≤ 2 * (m : ℤ)^2 + 4 * (m : ℤ) * max |a.1| |a.2| := by
  have _ := ha
  have hb' : |b.1| ≤ (m : ℤ) ∧ |b.2| ≤ (m : ℤ) := by
    dsimp [int_box_two] at hb
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hb
    rcases hb with ⟨⟨hb1l, hb1u⟩, ⟨hb2l, hb2u⟩⟩
    exact ⟨abs_le.mpr ⟨hb1l, hb1u⟩, abs_le.mpr ⟨hb2l, hb2u⟩⟩
  have hc' : |c.1| ≤ (m : ℤ) ∧ |c.2| ≤ (m : ℤ) := by
    dsimp [int_box_two] at hc
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hc
    rcases hc with ⟨⟨hc1l, hc1u⟩, ⟨hc2l, hc2u⟩⟩
    exact ⟨abs_le.mpr ⟨hc1l, hc1u⟩, abs_le.mpr ⟨hc2l, hc2u⟩⟩
  have h_bound : |davenport_det (b - a) (c - a)| ≤
      |b.1| * |c.2| + |b.2| * |c.1| + |a.1| * (|b.2| + |c.2|) + |a.2| * (|c.1| + |b.1|) := by
    have h_eq : davenport_det (b - a) (c - a) =
        (b.1 * c.2 - b.2 * c.1) + (a.1 * (b.2 - c.2) + a.2 * (c.1 - b.1)) := by
      dsimp [davenport_det]
      ring
    rw [h_eq]
    refine le_trans (abs_add_le _ _) ?_
    refine le_trans (add_le_add (abs_sub _ _) (abs_add_le _ _)) ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    have h1 : |a.1| * |b.2 - c.2| ≤ |a.1| * (|b.2| + |c.2|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
    have h2 : |a.2| * |c.1 - b.1| ≤ |a.2| * (|c.1| + |b.1|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
    linarith
  refine le_trans h_bound ?_
  have hb1 : |b.1| ≤ (m : ℤ) := hb'.1
  have hb2 : |b.2| ≤ (m : ℤ) := hb'.2
  have hc1 : |c.1| ≤ (m : ℤ) := hc'.1
  have hc2 : |c.2| ≤ (m : ℤ) := hc'.2
  have ha1 : |a.1| ≤ max |a.1| |a.2| := le_max_left _ _
  have ha2 : |a.2| ≤ max |a.1| |a.2| := le_max_right _ _
  have hm : 0 ≤ (m : ℤ) := Nat.cast_nonneg m
  have h0_b1 : 0 ≤ |b.1| := abs_nonneg _
  have h0_b2 : 0 ≤ |b.2| := abs_nonneg _
  have h0_c1 : 0 ≤ |c.1| := abs_nonneg _
  have h0_c2 : 0 ≤ |c.2| := abs_nonneg _
  have h0_a1 : 0 ≤ |a.1| := abs_nonneg _
  have h0_a2 : 0 ≤ |a.2| := abs_nonneg _
  have h0_M : 0 ≤ max |a.1| |a.2| := le_trans h0_a1 ha1
  nlinarith

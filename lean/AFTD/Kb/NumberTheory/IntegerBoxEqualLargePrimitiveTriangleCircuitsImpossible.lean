import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntegerBoxPrimitiveParallelChordGap
import AFTD.Kb.NumberTheory.EqualLargePrimitiveTrianglesForceParallel
import AFTD.Kb.NumberTheory.IntegerSquareTriangleDeterminantBound
import AFTD.Kb.NumberTheory.PrimitiveLargeTriangleUnscaled
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# integer_box_equal_large_primitive_triangle_circuits_impossible

Topic: elementary_number_theory   Node: 7545c6a82a0e

Provenance: helper lemma. arXiv:2610.16562, Conjecture 1 (supporting kernel and geometry)

Two distinct primitive positive kernel triangles in a square cannot share an edge and have equal length above 4m squared minus 2m.
-/

theorem integer_box_equal_large_primitive_triangle_circuits_impossible
    (m : ℕ) (hm : 2 ≤ m) (a b c d : ℤ × ℤ)
    (ha : a ∈ int_box_two m) (hb : b ∈ int_box_two m)
    (hc : c ∈ int_box_two m) (hd : d ∈ int_box_two m)
    (hcd : c ≠ d) (hind : a.1*b.2-a.2*b.1 ≠ 0)
    (r s t R S T : ℤ)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hR : 0 < R) (hS : 0 < S) (hT : 0 < T)
    (h1x : r*a.1+s*b.1+t*c.1 = 0) (h1y : r*a.2+s*b.2+t*c.2 = 0)
    (h2x : R*a.1+S*b.1+T*d.1 = 0) (h2y : R*a.2+S*b.2+T*d.2 = 0)
    (hp1 : ∀ n : ℕ, (n : ℤ) ∣ r → (n : ℤ) ∣ s → (n : ℤ) ∣ t → n ∣ 1)
    (hp2 : ∀ n : ℕ, (n : ℤ) ∣ R → (n : ℤ) ∣ S → (n : ℤ) ∣ T → n ∣ 1)
    (heq : r+s+t = R+S+T)
    (hlarge : ((4*m^2 - 2*m : ℕ) : ℤ) < r+s+t) : False := by
  have ha' := ha; have hb' := hb; have hc' := hc; have hd' := hd
  simp only [int_box_two, Finset.mem_product, Finset.mem_Icc] at ha' hb' hc' hd'
  have hmz : (2:ℤ) ≤ m := by exact_mod_cast hm
  have haB : -(m:ℤ) ≤ a.1 ∧ a.1 ≤ m ∧ -(m:ℤ) ≤ a.2 ∧ a.2 ≤ m := by simpa [and_assoc] using ha'
  have hbB : -(m:ℤ) ≤ b.1 ∧ b.1 ≤ m ∧ -(m:ℤ) ≤ b.2 ∧ b.2 ≤ m := by simpa [and_assoc] using hb'
  have hcB : -(m:ℤ) ≤ c.1 ∧ c.1 ≤ m ∧ -(m:ℤ) ≤ c.2 ∧ c.2 ≤ m := by simpa [and_assoc] using hc'
  have hdB : -(m:ℤ) ≤ d.1 ∧ d.1 ≤ m ∧ -(m:ℤ) ≤ d.2 ∧ d.2 ≤ m := by simpa [and_assoc] using hd'
  have harea1 := integer_square_triangle_determinant_bound (m:ℤ) (by omega) a b c haB hbB hcB
  have harea2 := integer_square_triangle_determinant_bound (m:ℤ) (by omega) a b d haB hbB hdB
  have hsub : 2*m ≤ 4*m^2 := by nlinarith
  have hcast : ((4*m^2 - 2*m : ℕ) : ℤ) = 4*(m:ℤ)^2-2*(m:ℤ) := by
    rw [Nat.cast_sub hsub]
    push_cast
    ring
  rw [hcast] at hlarge
  have hhalf : 4*(m:ℤ)^2 < 2*(r+s+t) := by nlinarith
  obtain ⟨hparallel,hprim⟩ := equal_large_primitive_triangles_force_parallel a b c d r s t R S T
    (4*(m:ℤ)^2) hr hs ht hR hS hT h1x h1y h2x h2y hind hp1 hp2 harea1 harea2 heq hhalf
  have hgap := integer_box_primitive_parallel_chord_gap m hm a b c d ha hb hc hd hcd hparallel hprim
  have hgap' : |(b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)| ≤
      ((4*m^2 - 2*m : ℕ) : ℤ) := by
    have hz : (((b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)).natAbs : ℤ) ≤
        ((4*m^2 - 2*m : ℕ) : ℤ) := by exact_mod_cast hgap
    simpa only [Int.natCast_natAbs] using hz
  obtain ⟨_,_,_,hlength⟩ := primitive_large_triangle_unscaled a b c r s t (4*(m:ℤ)^2)
    hr hs ht h1x h1y hind hp1 harea1 hhalf
  have hlen : |(b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)| = r+s+t := by
    rw [hlength]
    split_ifs
    · exact abs_of_pos (by omega)
    · rw [abs_neg,abs_of_pos (show 0 < r+s+t by omega)]
  rw [hcast,hlen] at hgap'
  omega

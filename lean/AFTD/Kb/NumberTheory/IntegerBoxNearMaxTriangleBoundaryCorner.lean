import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.NumberTheory.IntegerSquareTriangleDeterminantBound

/-!
# integer_box_near_max_triangle_boundary_corner

Topic: elementary_number_theory   Node: a6282c9e7b4e

Provenance: helper lemma. arXiv:2610.16562, Theorem 1

A lattice triangle in the square with twice its area greater than four m squared minus two m has every vertex on the boundary and at least one at a corner.
-/

lemma integer_box_near_max_triangle_boundary_corner_mem_int_box_two
    (m : ℕ) (p : ℤ × ℤ) (hp : p ∈ int_box_two m) :
    -(m : ℤ) ≤ p.1 ∧ p.1 ≤ m ∧ -(m : ℤ) ≤ p.2 ∧ p.2 ≤ m := by
  dsimp [int_box_two] at hp
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
  exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩

lemma integer_box_near_max_triangle_boundary_corner_abs_area_swap_bc (a b c : ℤ × ℤ) :
    |integer_square_area_aux a c b| = |integer_square_area_aux a b c| := by
  have : integer_square_area_aux a b c = -integer_square_area_aux a c b := by
    dsimp [integer_square_area_aux]; ring
  rw [this, abs_neg]

lemma integer_box_near_max_triangle_boundary_corner_abs_area_swap_ab (a b c : ℤ × ℤ) :
    |integer_square_area_aux b a c| = |integer_square_area_aux a b c| := by
  have : integer_square_area_aux a b c = -integer_square_area_aux b a c := by
    dsimp [integer_square_area_aux]; ring
  rw [this, abs_neg]

lemma integer_box_near_max_triangle_boundary_corner_abs_area_cycle1 (a b c : ℤ × ℤ) :
    |integer_square_area_aux b c a| = |integer_square_area_aux a b c| := by
  have : integer_square_area_aux a b c = integer_square_area_aux b c a := by
    dsimp [integer_square_area_aux]; ring
  rw [this]

lemma integer_box_near_max_triangle_boundary_corner_abs_area_cycle2 (a b c : ℤ × ℤ) :
    |integer_square_area_aux c a b| = |integer_square_area_aux a b c| := by
  have : integer_square_area_aux a b c = integer_square_area_aux c a b := by
    dsimp [integer_square_area_aux]; ring
  rw [this]

lemma integer_box_near_max_triangle_boundary_corner_abs_area_swap_ac (a b c : ℤ × ℤ) :
    |integer_square_area_aux c b a| = |integer_square_area_aux a b c| := by
  have : integer_square_area_aux a b c = -integer_square_area_aux c b a := by
    dsimp [integer_square_area_aux]; ring
  rw [this, abs_neg]

lemma integer_box_near_max_triangle_boundary_corner_helper_ordered
    (m : ℤ) (hm : 1 ≤ m) (u v w : ℤ × ℤ)
    (hu : -m ≤ u.1 ∧ u.1 ≤ m ∧ -m ≤ u.2 ∧ u.2 ≤ m)
    (hv : -m ≤ v.1 ∧ v.1 ≤ m ∧ -m ≤ v.2 ∧ v.2 ≤ m)
    (hw : -m ≤ w.1 ∧ w.1 ≤ m ∧ -m ≤ w.2 ∧ w.2 ≤ m)
    (huv : u.1 ≤ v.1) (hvw : v.1 ≤ w.1)
    (harea : 4 * m^2 - 2 * m < |integer_square_area_aux u v w|) :
    |u.1| = m ∧ |w.1| = m ∧ |v.2| = m ∧ (|u.2| = m ∨ |w.2| = m) := by
  have abs_ne_m_bounds (x : ℤ) (hx : -m ≤ x ∧ x ≤ m) (h : |x| ≠ m) :
      x ≤ m - 1 ∧ -m + 1 ≤ x := by
    have h1 : x ≠ m := by
      intro heq
      rw [heq, abs_of_nonneg (by omega)] at h
      exact h rfl
    have h2 : x ≠ -m := by
      intro heq
      rw [heq, abs_neg, abs_of_nonneg (by omega)] at h
      exact h rfl
    omega
  have hu1 : u.1 = -m := by
    by_contra h
    have : u.1 ≥ -m + 1 := by omega
    have hle : |integer_square_area_aux u v w| ≤ 4 * m^2 - 2 * m := by
      dsimp [integer_square_area_aux]
      rw [abs_le]
      constructor
      · nlinarith
      · nlinarith
    linarith
  have hw1 : w.1 = m := by
    by_contra h
    have : w.1 ≤ m - 1 := by omega
    have hle : |integer_square_area_aux u v w| ≤ 4 * m^2 - 2 * m := by
      dsimp [integer_square_area_aux]
      rw [abs_le]
      constructor
      · nlinarith
      · nlinarith
    linarith
  have hv2 : |v.2| = m := by
    by_contra h
    obtain ⟨h1, h2⟩ := abs_ne_m_bounds v.2 hv.2.2 h
    have hle : |integer_square_area_aux u v w| ≤ 4 * m^2 - 2 * m := by
      dsimp [integer_square_area_aux]
      rw [abs_le]
      constructor
      · nlinarith
      · nlinarith
    linarith
  have hcorner : |u.2| = m ∨ |w.2| = m := by
    by_contra h
    obtain ⟨hnu, hnw⟩ : |u.2| ≠ m ∧ |w.2| ≠ m := by
      tauto
    obtain ⟨hu_le, hu_ge⟩ := abs_ne_m_bounds u.2 hu.2.2 hnu
    obtain ⟨hw_le, hw_ge⟩ := abs_ne_m_bounds w.2 hw.2.2 hnw
    rcases lt_trichotomy (integer_square_area_aux u v w) 0 with hneg | hzero | hpos
    · have hle : -(4 * m^2 - 2 * m) ≤ integer_square_area_aux u v w := by
        dsimp [integer_square_area_aux]
        nlinarith
      have : |integer_square_area_aux u v w| = -integer_square_area_aux u v w := abs_of_neg hneg
      linarith
    · rw [hzero, abs_zero] at harea
      nlinarith
    · have hle : integer_square_area_aux u v w ≤ 4 * m^2 - 2 * m := by
        dsimp [integer_square_area_aux]
        nlinarith
      have : |integer_square_area_aux u v w| = integer_square_area_aux u v w := abs_of_pos hpos
      linarith
  have habsu : |u.1| = m := by rw [hu1, abs_neg, abs_of_nonneg (by omega)]
  have habsw : |w.1| = m := by rw [hw1, abs_of_nonneg (by omega)]
  exact ⟨habsu, habsw, hv2, hcorner⟩

theorem integer_box_near_max_triangle_boundary_corner
    (m : ℕ) (hm : 1 ≤ m) (a b c : ℤ × ℤ)
    (ha : a ∈ int_box_two m) (hb : b ∈ int_box_two m) (hc : c ∈ int_box_two m)
    (harea : 4*m^2 - 2*m <
      ((b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)).natAbs) :
    ((|a.1| = (m : ℤ) ∨ |a.2| = (m : ℤ)) ∧
     (|b.1| = (m : ℤ) ∨ |b.2| = (m : ℤ)) ∧
     (|c.1| = (m : ℤ) ∨ |c.2| = (m : ℤ))) ∧
    ((|a.1| = (m : ℤ) ∧ |a.2| = (m : ℤ)) ∨
     (|b.1| = (m : ℤ) ∧ |b.2| = (m : ℤ)) ∨
     (|c.1| = (m : ℤ) ∧ |c.2| = (m : ℤ))) := by
  have ha' := integer_box_near_max_triangle_boundary_corner_mem_int_box_two m a ha
  have hb' := integer_box_near_max_triangle_boundary_corner_mem_int_box_two m b hb
  have hc' := integer_box_near_max_triangle_boundary_corner_mem_int_box_two m c hc
  have hm_int : 1 ≤ (m : ℤ) := by omega
  have hle : 2 * m ≤ 4 * m^2 := by
    have : 2 ≤ 4 * m := by omega
    nlinarith
  have hcast : ((4 * m^2 - 2 * m : ℕ) : ℤ) = 4 * (m : ℤ)^2 - 2 * (m : ℤ) := by
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hnat : ((integer_square_area_aux a b c).natAbs : ℤ) = |integer_square_area_aux a b c| :=
    Int.natCast_natAbs (integer_square_area_aux a b c)
  have hlt : 4 * (m : ℤ)^2 - 2 * (m : ℤ) < |integer_square_area_aux a b c| := by
    have hlt0 : ((4 * m^2 - 2 * m : ℕ) : ℤ) < ((integer_square_area_aux a b c).natAbs : ℤ) :=
      Nat.cast_lt.mpr harea
    rwa [hcast, hnat] at hlt0
  by_cases hab : a.1 ≤ b.1
  · by_cases hbc : b.1 ≤ c.1
    · have H := integer_box_near_max_triangle_boundary_corner_helper_ordered (m : ℤ) hm_int a b c ha' hb' hc' hab hbc hlt
      tauto
    · by_cases hac : a.1 ≤ c.1
      · have hbc' : c.1 ≤ b.1 := by omega
        have hlt' : 4 * (m : ℤ)^2 - 2 * (m : ℤ) < |integer_square_area_aux a c b| := by
          rwa [integer_box_near_max_triangle_boundary_corner_abs_area_swap_bc]
        have H := integer_box_near_max_triangle_boundary_corner_helper_ordered (m : ℤ) hm_int a c b ha' hc' hb' hac hbc' hlt'
        tauto
      · have hca : c.1 ≤ a.1 := by omega
        have hlt' : 4 * (m : ℤ)^2 - 2 * (m : ℤ) < |integer_square_area_aux c a b| := by
          rwa [integer_box_near_max_triangle_boundary_corner_abs_area_cycle2]
        have H := integer_box_near_max_triangle_boundary_corner_helper_ordered (m : ℤ) hm_int c a b hc' ha' hb' hca hab hlt'
        tauto
  · by_cases hac : a.1 ≤ c.1
    · have hba : b.1 ≤ a.1 := by omega
      have hlt' : 4 * (m : ℤ)^2 - 2 * (m : ℤ) < |integer_square_area_aux b a c| := by
        rwa [integer_box_near_max_triangle_boundary_corner_abs_area_swap_ab]
      have H := integer_box_near_max_triangle_boundary_corner_helper_ordered (m : ℤ) hm_int b a c hb' ha' hc' hba hac hlt'
      tauto
    · by_cases hbc : b.1 ≤ c.1
      · have hca : c.1 ≤ a.1 := by omega
        have hlt' : 4 * (m : ℤ)^2 - 2 * (m : ℤ) < |integer_square_area_aux b c a| := by
          rwa [integer_box_near_max_triangle_boundary_corner_abs_area_cycle1]
        have H := integer_box_near_max_triangle_boundary_corner_helper_ordered (m : ℤ) hm_int b c a hb' hc' ha' hbc hca hlt'
        tauto
      · have hcb : c.1 ≤ b.1 := by omega
        have hba : b.1 ≤ a.1 := by omega
        have hlt' : 4 * (m : ℤ)^2 - 2 * (m : ℤ) < |integer_square_area_aux c b a| := by
          rwa [integer_box_near_max_triangle_boundary_corner_abs_area_swap_ac]
        have H := integer_box_near_max_triangle_boundary_corner_helper_ordered (m : ℤ) hm_int c b a hc' hb' ha' hcb hba hlt'
        tauto

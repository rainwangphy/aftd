import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.IntegerBoxParallelChordsOrientedGap
import AFTD.Kb.NumberTheory.IntegerBoxParallelLargeAreaSides
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# integer_box_parallel_chord_large_area_axis

Topic: elementary_number_theory   Node: 4d22a884a821

Provenance: helper lemma. arXiv:2610.16562, Conjecture 1 (supporting geometry)

Two distinct parallel lattice chords in a square whose associated triangle has twice area greater than 4m squared minus 2m must lie on opposite sides of the square, and the first chord spans its entire side.
-/

theorem integer_box_parallel_chord_large_area_axis
    (m : ℕ) (hm : 1 ≤ m) (a b c d : ℤ × ℤ)
    (ha : a ∈ int_box_two m) (hb : b ∈ int_box_two m)
    (hc : c ∈ int_box_two m) (hd : d ∈ int_box_two m)
    (hcd : c ≠ d)
    (hparallel : (b.1-a.1)*(d.2-c.2) = (b.2-a.2)*(d.1-c.1))
    (hlarge : 4*m^2 - 2*m <
      ((b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)).natAbs) :
    (a.1 = b.1 ∧ |a.1| = (m : ℤ) ∧ |a.2-b.2| = (2 * (m : ℤ)) ∧
      c.1 = -a.1 ∧ d.1 = -a.1) ∨
    (a.2 = b.2 ∧ |a.2| = (m : ℤ) ∧ |a.1-b.1| = (2 * (m : ℤ)) ∧
      c.2 = -a.2 ∧ d.2 = -a.2) := by
  have ha' := ha; have hb' := hb; have hc' := hc; have hd' := hd
  simp only [int_box_two, Finset.mem_product, Finset.mem_Icc] at ha' hb' hc' hd'
  let M : ℤ := m
  have hM : 1 ≤ M := by dsimp [M]; exact_mod_cast hm
  have hsub : 2*m ≤ 4*m^2 := by nlinarith
  have hlarge' : ((4*m^2 - 2*m : ℕ) : ℤ) <
      |(b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)| := by
    have hcast' : ((4*m^2 - 2*m : ℕ) : ℤ) <
        (((b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)).natAbs : ℤ) := by
      exact_mod_cast hlarge
    simpa only [Int.natCast_natAbs] using hcast'
  have hcast : ((4*m^2 - 2*m : ℕ) : ℤ) = (2*M)^2-2*M := by
    dsimp [M]
    rw [Nat.cast_sub hsub]
    push_cast
    ring
  rw [hcast] at hlarge'
  have hneq : c.1+M ≠ d.1+M ∨ c.2+M ≠ d.2+M := by
    by_contra! h
    apply hcd
    apply Prod.ext <;> omega
  have hpar : ((b.1+M)-(a.1+M))*((d.2+M)-(c.2+M)) =
      ((b.2+M)-(a.2+M))*((d.1+M)-(c.1+M)) := by
    convert hparallel using 1 <;> ring
  have harea : (2*M)^2-2*M <
      |((b.1+M)-(a.1+M))*((c.2+M)-(a.2+M)) -
       ((b.2+M)-(a.2+M))*((c.1+M)-(a.1+M))| := by
    convert hlarge' using 1 <;> congr 1 <;> ring
  have H := integer_box_parallel_large_area_sides (2*M)
    (a.1+M) (a.2+M) (b.1+M) (b.2+M)
    (c.1+M) (c.2+M) (d.1+M) (d.2+M)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hneq hpar harea
  rcases H with ⟨heq,hside,hspan,hcside,hdside⟩ | ⟨heq,hside,hspan,hcside,hdside⟩
  · left
    have ha_side : |a.1|=M := by
      rcases hside with h | h
      · have he : a.1 = -M := by omega
        rw [he,abs_neg,abs_of_nonneg (by omega : 0 ≤ M)]
      · have he : a.1 = M := by omega
        rw [he,abs_of_nonneg (by omega : 0 ≤ M)]
    have hspan' : |a.2-b.2| = 2*M := by
      convert hspan using 1 <;> congr 1 <;> ring
    exact ⟨by omega,ha_side,hspan',by omega,by omega⟩
  · right
    have ha_side : |a.2|=M := by
      rcases hside with h | h
      · have he : a.2 = -M := by omega
        rw [he,abs_neg,abs_of_nonneg (by omega : 0 ≤ M)]
      · have he : a.2 = M := by omega
        rw [he,abs_of_nonneg (by omega : 0 ≤ M)]
    have hspan' : |a.1-b.1| = 2*M := by
      convert hspan using 1 <;> congr 1 <;> ring
    exact ⟨by omega,ha_side,hspan',by omega,by omega⟩

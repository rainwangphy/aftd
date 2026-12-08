import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.DavenportThreePointDetSumLeSpread
import AFTD.Kb.NumberTheory.DavenportBoxThreeDetCornerNormalForm
import AFTD.Kb.NumberTheory.DavenportBoxCornerDeficit
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvdSpecAndBounds
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.NumberTheory.TriangleBoundFromCornerArithmetic
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# davenport_box_primitive_triangle_bound

Topic: elementary_number_theory   Node: 1fa73842881d

Provenance: helper lemma. step towards davenport_box_minimal_zero_sum_card_le_of_support_three

If a, b, c lie in the box [-m,m]^2 and their three determinants are nonzero with a common sign, then the sum of the absolute determinants divided by their gcd is at most 4m squared minus the smallest prime not dividing m.
-/

/-- Primitive same-sign box triangle bound: (|det(b,c)|+|det(c,a)|+|det(a,b)|)/gcd <= 4m^2 - q(m). -/
theorem davenport_box_primitive_triangle_bound (m : ℕ) (hm : 2 ≤ m) (a b c : ℤ × ℤ)
    (ha : a ∈ int_box_two m) (hb : b ∈ int_box_two m) (hc : c ∈ int_box_two m)
    (hd : (0 < davenport_det b c ∧ 0 < davenport_det c a ∧ 0 < davenport_det a b) ∨
      (davenport_det b c < 0 ∧ davenport_det c a < 0 ∧ davenport_det a b < 0)) :
    ((davenport_det b c).natAbs + (davenport_det c a).natAbs + (davenport_det a b).natAbs) /
      (((davenport_det b c).natAbs.gcd (davenport_det c a).natAbs).gcd
        (davenport_det a b).natAbs) ≤ 4*m^2 - nat_least_prime_not_dvd m := by
  have ha' := ha; have hb' := hb; have hc' := hc
  simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at ha' hb' hc'
  have hWab : |a.1-b.1| ≤ ((2*m:ℕ):ℤ) := by push_cast; rw [abs_le]; omega
  have hWac : |a.1-c.1| ≤ ((2*m:ℕ):ℤ) := by push_cast; rw [abs_le]; omega
  have hWbc : |b.1-c.1| ≤ ((2*m:ℕ):ℤ) := by push_cast; rw [abs_le]; omega
  have hHab : |a.2-b.2| ≤ ((2*m:ℕ):ℤ) := by push_cast; rw [abs_le]; omega
  have hHac : |a.2-c.2| ≤ ((2*m:ℕ):ℤ) := by push_cast; rw [abs_le]; omega
  have hHbc : |b.2-c.2| ≤ ((2*m:ℕ):ℤ) := by push_cast; rw [abs_le]; omega
  have hS := davenport_three_point_det_sum_le_spread a b c (2*m) (2*m)
    hWab hWac hWbc hHab hHac hHbc hd
  have hS' : (davenport_det b c).natAbs + (davenport_det c a).natAbs + (davenport_det a b).natAbs ≤ 4*m^2 := by
    nlinarith [hS]
  obtain ⟨_,_,hq2,hqm⟩ := nat_least_prime_not_dvd_spec_and_bounds m hm
  apply triangle_bound_from_corner_arithmetic m (nat_least_prime_not_dvd m)
    ((davenport_det b c).natAbs + (davenport_det c a).natAbs + (davenport_det a b).natAbs)
    (((davenport_det b c).natAbs.gcd (davenport_det c a).natAbs).gcd (davenport_det a b).natAbs)
    hm hS' hq2 hqm
  · intro hbig
    obtain ⟨s,t,hs,hs2,ht,ht2,hS,hG⟩ := davenport_box_three_det_corner_normal_form m hm a b c ha hb hc hd hbig
    exact ⟨s,t,hs,hs2,ht,ht2,hS,hG.symm⟩
  · intro s t hs hs2 ht ht2 hg
    exact davenport_box_corner_deficit m s t hm hs hs2 ht ht2 hg

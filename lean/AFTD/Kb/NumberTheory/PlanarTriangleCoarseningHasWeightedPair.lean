import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.DavenportTriangleWeight
import AFTD.Kb.NumberTheory.DavenportTriangleWeightDvdThirdCoefficient
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# planar_triangle_coarsening_has_weighted_pair

Topic: elementary_number_theory   Node: 4d704bab1d01

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1

For anchors a,b with positive determinant and a reference c, let each outside term have integer coordinates relative to a,b,c whose c coefficient t is positive. If the multiplicity-weighted sum of those coefficients, times the reference cofactor gcd, is at most det(a,b), the weighted determinant criterion holds.
-/

theorem planar_triangle_coarsening_has_weighted_pair
    {ι : Type*} (S : Finset ι) (a b c : ℤ×ℤ) (P : ι → ℤ×ℤ) (x u v t : ι → ℤ)
    (hD : 0 < davenport_det a b) (hx : ∀ i ∈ S,0 ≤ x i) (ht : ∀ i ∈ S,0 < t i)
    (h1 : ∀ i ∈ S,(P i).1=u i*a.1+v i*b.1+t i*c.1)
    (h2 : ∀ i ∈ S,(P i).2=u i*a.2+v i*b.2+t i*c.2)
    (hcount : (∑ i ∈ S,x i*t i)*(davenport_triangle_weight a b c:ℤ) ≤ davenport_det a b) :
    (∑ i ∈ S,x i*(davenport_triangle_weight a b (P i):ℤ)) ≤ davenport_det a b := by
  apply le_trans _ hcount
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i h
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hx i h)
  have hh := davenport_triangle_weight_dvd_third_coefficient a b c (P i) (u i) (v i) (t i) (h1 i h) (h2 i h)
  have pos : 0 < (t i).natAbs := Int.natAbs_pos.mpr (ht i h).ne'
  have hd : 0 < (davenport_det a b).natAbs := Int.natAbs_pos.mpr hD.ne'
  have hw : 0 < davenport_triangle_weight a b c := Nat.gcd_pos_of_pos_right _ hd
  have le := Nat.le_of_dvd (Nat.mul_pos pos hw) hh
  have cast := (Nat.cast_le (α:=ℤ)).mpr le
  rwa [Nat.cast_mul,Int.natCast_natAbs,abs_of_pos (ht i h)] at cast

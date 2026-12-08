import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.DavenportTriangleWeight

/-!
# davenport_triangle_weight_dvd_third_coefficient

Topic: elementary_number_theory   Node: 28156082da8c

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1

If an integer point is u times a plus v times b plus t times c, its cofactor gcd with anchors a and b divides the absolute value of t times the cofactor gcd of a,b,c.
-/

theorem davenport_triangle_weight_dvd_third_coefficient (a b c p : ℤ×ℤ) (u v t : ℤ)
    (hx : p.1=u*a.1+v*b.1+t*c.1) (hy : p.2=u*a.2+v*b.2+t*c.2) :
    davenport_triangle_weight a b p ∣ t.natAbs * davenport_triangle_weight a b c := by
  let w := davenport_triangle_weight a b p
  have natdiv (z : ℤ) (h : (w:ℤ) ∣ z) : w ∣ z.natAbs := by
    rcases h with ⟨y,hy⟩; exact ⟨y.natAbs,by rw [hy,Int.natAbs_mul,Int.natAbs_natCast]⟩
  have intdiv (z : ℤ) (h : w ∣ z.natAbs) : (w:ℤ) ∣ z := by
    have hh : (w:ℤ) ∣ (z.natAbs:ℤ) := by exact_mod_cast h
    rw [Int.natCast_natAbs] at hh
    exact (dvd_abs _ _).mp hh
  have h0 : (w:ℤ) ∣ davenport_det a b := intdiv _ (Nat.gcd_dvd_right ..)
  have h1 : (w:ℤ) ∣ davenport_det b p := intdiv _ ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..))
  have h2 : (w:ℤ) ∣ davenport_det p a := intdiv _ ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..))
  have e1 : t*davenport_det b c=davenport_det b p+u*davenport_det a b := by dsimp [davenport_det]; rw [hx,hy]; ring
  have e2 : t*davenport_det c a=davenport_det p a+v*davenport_det a b := by dsimp [davenport_det]; rw [hx,hy]; ring
  have c1 := natdiv (t*davenport_det b c) (e1 ▸ dvd_add h1 (dvd_mul_of_dvd_right h0 _))
  have c2 := natdiv (t*davenport_det c a) (e2 ▸ dvd_add h2 (dvd_mul_of_dvd_right h0 _))
  have c0 := natdiv (t*davenport_det a b) (dvd_mul_of_dvd_right h0 _)
  rw [Int.natAbs_mul] at c0 c1 c2
  change w ∣ t.natAbs*(((davenport_det b c).natAbs.gcd (davenport_det c a).natAbs).gcd (davenport_det a b).natAbs)
  rw [←Nat.gcd_mul_left,←Nat.gcd_mul_left]
  exact Nat.dvd_gcd (Nat.dvd_gcd c1 c2) c0

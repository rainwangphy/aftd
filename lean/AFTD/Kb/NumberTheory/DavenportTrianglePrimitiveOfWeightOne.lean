import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.DavenportTriangleWeight

/-!
# davenport_triangle_primitive_of_weight_one

Topic: elementary_number_theory   Node: c86d161a75e0

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1

Cofactor gcd one implies that any common natural divisor of the three cofactors divides one.
-/

theorem davenport_triangle_primitive_of_weight_one (a b c : ℤ × ℤ)
    (h : davenport_triangle_weight a b c=1) :
    ∀ d : ℕ, (d:ℤ) ∣ davenport_det a b → (d:ℤ) ∣ davenport_det b c →
      (d:ℤ) ∣ davenport_det c a → d ∣ 1 := by
  intro d h1 h2 h3
  have dvdAbs (t : ℤ) (ht : (d:ℤ) ∣ t) : d ∣ t.natAbs := by
    obtain ⟨u,hu⟩ := ht
    exact ⟨u.natAbs,by rw [hu,Int.natAbs_mul,Int.natAbs_natCast]⟩
  rw [←h]
  exact Nat.dvd_gcd (Nat.dvd_gcd (dvdAbs _ h2) (dvdAbs _ h3)) (dvdAbs _ h1)

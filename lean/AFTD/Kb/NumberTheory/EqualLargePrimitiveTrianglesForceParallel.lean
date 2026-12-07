import AFTD.Prelude
import AFTD.Kb.NumberTheory.PrimitiveLargeTriangleUnscaled
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# equal_large_primitive_triangles_force_parallel

Topic: elementary_number_theory   Node: 3287998af488

Provenance: helper lemma. arXiv:2610.16562, Conjecture 1 (kernel coefficient interface)

Two equally long positive primitive kernel triangles sharing an edge, each above half a common triangle-area bound, have parallel remaining edge and primitive cofactors.
-/

theorem equal_large_primitive_triangles_force_parallel
    (a b c d : ℤ × ℤ) (r s t R S T U : ℤ)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hR : 0 < R) (hS : 0 < S) (hT : 0 < T)
    (h1x : r*a.1+s*b.1+t*c.1 = 0) (h1y : r*a.2+s*b.2+t*c.2 = 0)
    (h2x : R*a.1+S*b.1+T*d.1 = 0) (h2y : R*a.2+S*b.2+T*d.2 = 0)
    (hind : a.1*b.2-a.2*b.1 ≠ 0)
    (hp1 : ∀ n : ℕ, (n:ℤ) ∣ r → (n:ℤ) ∣ s → (n:ℤ) ∣ t → n ∣ 1)
    (hp2 : ∀ n : ℕ, (n:ℤ) ∣ R → (n:ℤ) ∣ S → (n:ℤ) ∣ T → n ∣ 1)
    (harea1 : |(b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)| ≤ U)
    (harea2 : |(b.1-a.1)*(d.2-a.2)-(b.2-a.2)*(d.1-a.1)| ≤ U)
    (heq : r+s+t=R+S+T) (hlarge : U < 2*(r+s+t)) :
    (b.1-a.1)*(d.2-c.2) = (b.2-a.2)*(d.1-c.1) ∧
    (∀ n : ℕ, (n:ℤ) ∣ (a.1*b.2-a.2*b.1) →
      (n:ℤ) ∣ (b.1*c.2-b.2*c.1) →
      (n:ℤ) ∣ (c.1*a.2-c.2*a.1) → n ∣ 1) := by
  obtain ⟨ha,hb,hc,hd⟩ :=
    primitive_large_triangle_unscaled a b c r s t U hr hs ht h1x h1y hind hp1 harea1 hlarge
  obtain ⟨ha2,hb2,hc2,hd2⟩ :=
    primitive_large_triangle_unscaled a b d R S T U hR hS hT h2x h2y hind hp2 harea2 (by omega)
  constructor
  · have he : (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1) =
       (b.1-a.1)*(d.2-a.2)-(b.2-a.2)*(d.1-a.1) := by
      rw [hd,hd2,heq]
    nlinarith [he]
  · intro n h0 h1 h2
    apply hp1 n
    · have h : (n:ℤ) ∣ |b.1*c.2-b.2*c.1| := (dvd_abs _ _).mpr h1
      simpa [ha] using h
    · have h : (n:ℤ) ∣ |c.1*a.2-c.2*a.1| := (dvd_abs _ _).mpr h2
      simpa [hb] using h
    · have h : (n:ℤ) ∣ |a.1*b.2-a.2*b.1| := (dvd_abs _ _).mpr h0
      simpa [hc] using h

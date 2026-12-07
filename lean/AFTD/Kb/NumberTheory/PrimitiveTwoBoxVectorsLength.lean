import AFTD.Prelude
import AFTD.Kb.NumberTheory.PrimitiveTwoBoundedOpposites
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# primitive_two_box_vectors_length

Topic: elementary_number_theory   Node: fc8dc6e1c3f1

Provenance: helper lemma. arXiv:2610.16562, Conjecture 1 (supporting kernel and geometry)

A primitive positive zero relation between two distinct square-box vectors has coefficient sum at most 2m.
-/

theorem primitive_two_box_vectors_length
    (m : ℕ) (a b : ℤ × ℤ) (hab : a ≠ b)
    (ha : a ∈ int_box_two m) (hb : b ∈ int_box_two m)
    (p q : ℤ) (hp : 0 < p) (hq : 0 < q)
    (hx : p*a.1+q*b.1=0) (hy : p*a.2+q*b.2=0)
    (hprim : ∀ n : ℕ, (n:ℤ) ∣ p → (n:ℤ) ∣ q → n ∣ 1) :
    p+q ≤ 2*(m:ℤ) := by
  have ha' := ha; have hb' := hb
  simp only [int_box_two, Finset.mem_product, Finset.mem_Icc] at ha' hb'
  have ha1 : |a.1| ≤ (m:ℤ) := by rw [abs_le]; omega
  have ha2 : |a.2| ≤ (m:ℤ) := by rw [abs_le]; omega
  have hb1 : |b.1| ≤ (m:ℤ) := by rw [abs_le]; omega
  have hb2 : |b.2| ≤ (m:ℤ) := by rw [abs_le]; omega
  have hne : a.1 ≠ 0 ∨ a.2 ≠ 0 := by
    by_contra! h
    have hbx : b.1=0 := by
      have h0 : q*b.1=0 := by simpa [h.1] using hx
      exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hq)
    have hby : b.2=0 := by
      have h0 : q*b.2=0 := by simpa [h.2] using hy
      exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hq)
    apply hab
    apply Prod.ext <;> omega
  rcases hne with h1 | h2
  · exact primitive_two_bounded_opposites (m:ℤ) p q a.1 b.1 (by omega) hp hq ha1 hb1 h1 hx hprim
  · exact primitive_two_bounded_opposites (m:ℤ) p q a.2 b.2 (by omega) hp hq ha2 hb2 h2 hy hprim

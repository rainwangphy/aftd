import AFTD.Prelude
import AFTD.Kb.NumberTheory.PrimitivePositiveTriangleCofactors
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# primitive_large_triangle_unscaled

Topic: elementary_number_theory   Node: 697e61d3661b

Provenance: helper lemma. arXiv:2610.16562, Conjecture 1 (kernel coefficient interface)

When a primitive positive three-column kernel is longer than half an upper bound on its triangle area, its coefficients are exactly its absolute cofactors and its signed triangle area is their signed sum.
-/

theorem primitive_large_triangle_unscaled
    (a b c : ℤ × ℤ) (r s t U : ℤ)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hx : r*a.1+s*b.1+t*c.1 = 0)
    (hy : r*a.2+s*b.2+t*c.2 = 0)
    (hind : a.1*b.2-a.2*b.1 ≠ 0)
    (hprim : ∀ n : ℕ, (n:ℤ) ∣ r → (n:ℤ) ∣ s → (n:ℤ) ∣ t → n ∣ 1)
    (harea : |(b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)| ≤ U)
    (hlarge : U < 2*(r+s+t)) :
    |b.1*c.2-b.2*c.1| = r ∧
    |c.1*a.2-c.2*a.1| = s ∧
    |a.1*b.2-a.2*b.1| = t ∧
    ((b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)) =
      (if 0 < a.1*b.2-a.2*b.1 then r+s+t else -(r+s+t)) := by
  let A : ℤ := b.1*c.2-b.2*c.1
  let B : ℤ := c.1*a.2-c.2*a.1
  let C : ℤ := a.1*b.2-a.2*b.1
  let D : ℤ := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
  obtain ⟨k,hk,ha,hb,hc⟩ := primitive_positive_triangle_cofactors a b c r s t hr hs ht hx hy hind hprim
  have ha' : |A|=(k:ℤ)*r := ha
  have hb' : |B|=(k:ℤ)*s := hb
  have hc' : |C|=(k:ℤ)*t := hc
  have e1 : t*A=r*C := by
    dsimp [A,C]
    linear_combination b.1*hy - b.2*hx
  have e2 : t*B=s*C := by
    dsimp [B,C]
    linear_combination a.2*hx - a.1*hy
  have hD : D=A+B+C := by dsimp [A,B,C,D]; ring
  have hC : C ≠ 0 := hind
  have hsign : (0<C ∧ 0<A ∧ 0<B) ∨ (C<0 ∧ A<0 ∧ B<0) := by
    rcases lt_or_gt_of_ne hC with hneg | hpos
    · right
      have ha0 : A < 0 := by nlinarith [mul_neg_of_pos_of_neg hr hneg]
      have hb0 : B < 0 := by nlinarith [mul_neg_of_pos_of_neg hs hneg]
      exact ⟨hneg,ha0,hb0⟩
    · left
      have ha0 : 0 < A := by nlinarith [mul_pos hr hpos]
      have hb0 : 0 < B := by nlinarith [mul_pos hs hpos]
      exact ⟨hpos,ha0,hb0⟩
  have hsum : |D|=|A|+|B|+|C| := by
    rcases hsign with ⟨hp,ha0,hb0⟩ | ⟨hn,ha0,hb0⟩
    · rw [hD,abs_of_pos (by omega : 0 < A+B+C), abs_of_pos ha0,abs_of_pos hb0,abs_of_pos hp]
    · rw [hD,abs_of_neg (by omega : A+B+C < 0), abs_of_neg ha0,abs_of_neg hb0,abs_of_neg hn]
      ring
  have htotal : |D|=(k:ℤ)*(r+s+t) := by rw [hsum,ha',hb',hc']; ring
  have hku : (k:ℤ) ≤ 1 := by
    by_contra! hn
    have hp : 0 ≤ ((k:ℤ)-2)*(r+s+t) :=
      mul_nonneg (by omega) (by omega)
    change |D| ≤ U at harea
    nlinarith
  have hk1 : k=1 := by omega
  subst k
  simp only [Nat.cast_one,one_mul] at ha' hb' hc'
  refine ⟨ha',hb',hc',?_⟩
  change D = (if 0<C then r+s+t else -(r+s+t))
  rcases hsign with ⟨hp,ha0,hb0⟩ | ⟨hn,ha0,hb0⟩
  · simp only [hp,if_true]
    rw [abs_of_pos ha0] at ha'
    rw [abs_of_pos hb0] at hb'
    rw [abs_of_pos hp] at hc'
    omega
  · simp only [not_lt.mpr (le_of_lt hn),if_false]
    rw [abs_of_neg ha0] at ha'
    rw [abs_of_neg hb0] at hb'
    rw [abs_of_neg hn] at hc'
    omega

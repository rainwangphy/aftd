import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# integer_square_triangle_determinant_bound

Topic: elementary_number_theory   Node: e825db9c6efb

Provenance: helper lemma.

The absolute determinant of any triangle inscribed in the integer square [−m,m]² is at most 4m².
-/

def integer_square_area_aux (a b c : ℤ × ℤ) : ℤ :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

lemma integer_square_ordered_area_bound_aux (m : ℤ) (hm : 0 ≤ m)
    (a b c : ℤ × ℤ)
    (ha : -m ≤ a.1 ∧ a.1 ≤ m ∧ -m ≤ a.2 ∧ a.2 ≤ m)
    (hb : -m ≤ b.1 ∧ b.1 ≤ m ∧ -m ≤ b.2 ∧ b.2 ≤ m)
    (hc : -m ≤ c.1 ∧ c.1 ≤ m ∧ -m ≤ c.2 ∧ c.2 ≤ m)
    (hab : a.1 ≤ b.1) (hbc : b.1 ≤ c.1) :
    |integer_square_area_aux a b c| ≤ 4*m^2 := by
  have hp : 0 ≤ b.1-a.1 := by omega
  have hq : 0 ≤ c.1-b.1 := by omega
  have hsum : 0 ≤ c.1-a.1 := by omega
  have hwidth : 0 ≤ 2*m-(c.1-a.1) := by omega
  have hw := mul_nonneg hm hwidth
  have ha1 := mul_nonneg hq (show 0 ≤ m-a.2 by omega)
  have ha2 := mul_nonneg hp (show 0 ≤ m-c.2 by omega)
  have hb1 := mul_nonneg hsum (show 0 ≤ m+b.2 by omega)
  have ha3 := mul_nonneg hq (show 0 ≤ m+a.2 by omega)
  have ha4 := mul_nonneg hp (show 0 ≤ m+c.2 by omega)
  have hb2 := mul_nonneg hsum (show 0 ≤ m-b.2 by omega)
  rw [abs_le]
  dsimp [integer_square_area_aux]
  constructor <;> nlinarith

theorem integer_square_triangle_determinant_bound (m : ℤ) (hm : 0 ≤ m)
    (u v w : ℤ × ℤ)
    (hu : -m ≤ u.1 ∧ u.1 ≤ m ∧ -m ≤ u.2 ∧ u.2 ≤ m)
    (hv : -m ≤ v.1 ∧ v.1 ≤ m ∧ -m ≤ v.2 ∧ v.2 ≤ m)
    (hw : -m ≤ w.1 ∧ w.1 ≤ m ∧ -m ≤ w.2 ∧ w.2 ≤ m) :
    |(v.1-u.1)*(w.2-u.2)-(v.2-u.2)*(w.1-u.1)| ≤ 4*m^2 := by
  change |integer_square_area_aux u v w| ≤ 4*m^2
  by_cases huv : u.1 ≤ v.1
  · by_cases hvw : v.1 ≤ w.1
    · exact integer_square_ordered_area_bound_aux m hm u v w hu hv hw huv hvw
    · by_cases huw : u.1 ≤ w.1
      · have H := integer_square_ordered_area_bound_aux m hm u w v hu hw hv huw (by omega)
        have he : integer_square_area_aux u v w = -integer_square_area_aux u w v := by dsimp [integer_square_area_aux]; ring
        rw [he,abs_neg]; exact H
      · have H := integer_square_ordered_area_bound_aux m hm w u v hw hu hv (by omega) huv
        have he : integer_square_area_aux u v w = integer_square_area_aux w u v := by dsimp [integer_square_area_aux]; ring
        rw [he]; exact H
  · by_cases huw : u.1 ≤ w.1
    · have H := integer_square_ordered_area_bound_aux m hm v u w hv hu hw (by omega) huw
      have he : integer_square_area_aux u v w = -integer_square_area_aux v u w := by dsimp [integer_square_area_aux]; ring
      rw [he,abs_neg]; exact H
    · by_cases hvw : v.1 ≤ w.1
      · have H := integer_square_ordered_area_bound_aux m hm v w u hv hw hu hvw (by omega)
        have he : integer_square_area_aux u v w = integer_square_area_aux v w u := by dsimp [integer_square_area_aux]; ring
        rw [he]; exact H
      · have H := integer_square_ordered_area_bound_aux m hm w v u hw hv hu (by omega) (by omega)
        have he : integer_square_area_aux u v w = -integer_square_area_aux w v u := by dsimp [integer_square_area_aux]; ring
        rw [he,abs_neg]; exact H

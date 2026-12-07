import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# davenport_three_point_det_sum_le_spread

Topic: elementary_number_theory   Node: a318cd1b95ef

Provenance: helper lemma. step towards davenport_box_minimal_zero_sum_card_le_of_support_three

If the three points have x-coordinate spread at most W and y-coordinate spread at most H, and the three determinants det(b,c), det(c,a), det(a,b) are nonzero with a common sign, then the sum of their absolute values is at most W times H. (An inscribed triangle has area at most half the enclosing rectangle.)
-/

def davenport_spread_area_aux (a b c : ℤ × ℤ) : ℤ :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

lemma davenport_ordered_spread_aux (W H : ℤ) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (a b c : ℤ × ℤ) (hab : a.1 ≤ b.1) (hbc : b.1 ≤ c.1)
    (hw : |c.1-a.1| ≤ W) (hya : |a.2-b.2| ≤ H) (hyc : |c.2-b.2| ≤ H) :
    |davenport_spread_area_aux a b c| ≤ W*H := by
  have hp : 0 ≤ b.1-a.1 := by omega
  have hq : 0 ≤ c.1-b.1 := by omega
  have hca : c.1-a.1 ≤ W := (abs_le.mp hw).2
  have hya' := abs_le.mp hya
  have hyc' := abs_le.mp hyc
  have hh := mul_nonneg hH (show 0 ≤ W-(c.1-a.1) by omega)
  have h1 := mul_nonneg hq (show 0 ≤ H-(a.2-b.2) by omega)
  have h2 := mul_nonneg hp (show 0 ≤ H-(c.2-b.2) by omega)
  have h3 := mul_nonneg hq (show 0 ≤ H+(a.2-b.2) by omega)
  have h4 := mul_nonneg hp (show 0 ≤ H+(c.2-b.2) by omega)
  rw [abs_le]
  dsimp [davenport_spread_area_aux]
  constructor <;> nlinarith

theorem davenport_abs_area_le_spread_aux (a b c : ℤ × ℤ) (W H : ℕ)
    (hWab : |a.1-b.1| ≤ (W:ℤ)) (hWac : |a.1-c.1| ≤ (W:ℤ)) (hWbc : |b.1-c.1| ≤ (W:ℤ))
    (hHab : |a.2-b.2| ≤ (H:ℤ)) (hHac : |a.2-c.2| ≤ (H:ℤ)) (hHbc : |b.2-c.2| ≤ (H:ℤ)) :
    |davenport_spread_area_aux a b c| ≤ (W:ℤ)*(H:ℤ) := by
  have hp (p q : ℤ) (h : |p-q| ≤ (W:ℤ)) : |q-p| ≤ (W:ℤ) := by simpa [abs_sub_comm] using h
  have hq (p q : ℤ) (h : |p-q| ≤ (H:ℤ)) : |q-p| ≤ (H:ℤ) := by simpa [abs_sub_comm] using h
  have hW : (0:ℤ) ≤ W := by positivity
  have hH : (0:ℤ) ≤ H := by positivity
  by_cases hab : a.1 ≤ b.1
  · by_cases hbc : b.1 ≤ c.1
    · exact davenport_ordered_spread_aux W H hW hH a b c hab hbc (hp _ _ hWac) hHab (hq _ _ hHbc)
    · by_cases hac : a.1 ≤ c.1
      · have K := davenport_ordered_spread_aux W H hW hH a c b hac (by omega) (hp _ _ hWab) hHac hHbc
        have he : davenport_spread_area_aux a b c = -davenport_spread_area_aux a c b := by dsimp [davenport_spread_area_aux]; ring
        rw [he,abs_neg]; exact K
      · have K := davenport_ordered_spread_aux W H hW hH c a b (by omega) hab hWbc (hq _ _ hHac) (hq _ _ hHab)
        have he : davenport_spread_area_aux a b c = davenport_spread_area_aux c a b := by dsimp [davenport_spread_area_aux]; ring
        rw [he]; exact K
  · by_cases hac : a.1 ≤ c.1
    · have K := davenport_ordered_spread_aux W H hW hH b a c (by omega) hac (hp _ _ hWbc) (hq _ _ hHab) (hq _ _ hHac)
      have he : davenport_spread_area_aux a b c = -davenport_spread_area_aux b a c := by dsimp [davenport_spread_area_aux]; ring
      rw [he,abs_neg]; exact K
    · by_cases hbc : b.1 ≤ c.1
      · have K := davenport_ordered_spread_aux W H hW hH b c a hbc (by omega) hWab hHbc hHac
        have he : davenport_spread_area_aux a b c = davenport_spread_area_aux b c a := by dsimp [davenport_spread_area_aux]; ring
        rw [he]; exact K
      · have K := davenport_ordered_spread_aux W H hW hH c b a (by omega) (by omega) hWac (hq _ _ hHbc) hHab
        have he : davenport_spread_area_aux a b c = -davenport_spread_area_aux c b a := by dsimp [davenport_spread_area_aux]; ring
        rw [he,abs_neg]; exact K

/-- Same-sign determinants with bounded coordinate spread: sum of absolute determinants <= W*H. -/
theorem davenport_three_point_det_sum_le_spread (a b c : ℤ × ℤ) (W H : ℕ)
    (hWab : |a.1 - b.1| ≤ (W:ℤ)) (hWac : |a.1 - c.1| ≤ (W:ℤ)) (hWbc : |b.1 - c.1| ≤ (W:ℤ))
    (hHab : |a.2 - b.2| ≤ (H:ℤ)) (hHac : |a.2 - c.2| ≤ (H:ℤ)) (hHbc : |b.2 - c.2| ≤ (H:ℤ))
    (hsign : (0 < davenport_det b c ∧ 0 < davenport_det c a ∧ 0 < davenport_det a b) ∨
      (davenport_det b c < 0 ∧ davenport_det c a < 0 ∧ davenport_det a b < 0)) :
    (davenport_det b c).natAbs + (davenport_det c a).natAbs + (davenport_det a b).natAbs ≤ W * H := by
  have hbound := davenport_abs_area_le_spread_aux a b c W H hWab hWac hWbc hHab hHac hHbc
  let A := davenport_det b c
  let B := davenport_det c a
  let C := davenport_det a b
  have he : davenport_spread_area_aux a b c=A+B+C := by
    dsimp [davenport_spread_area_aux,A,B,C,davenport_det]
    ring
  have habs : |A|+|B|+|C|=|davenport_spread_area_aux a b c| := by
    rw [he]
    rcases hsign with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
    · rw [abs_of_pos ha,abs_of_pos hb,abs_of_pos hc,abs_of_pos (by omega : 0 < A+B+C)]
    · rw [abs_of_neg ha,abs_of_neg hb,abs_of_neg hc,abs_of_neg (by omega : A+B+C < 0)]
      ring
  have hz : (((davenport_det b c).natAbs + (davenport_det c a).natAbs + (davenport_det a b).natAbs : ℕ):ℤ) ≤
      ((W*H:ℕ):ℤ) := by
    simp only [Nat.cast_add,Nat.cast_mul,Int.natCast_natAbs]
    change |A|+|B|+|C| ≤ (W:ℤ)*(H:ℤ)
    rw [habs]
    exact hbound
  exact_mod_cast hz

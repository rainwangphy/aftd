import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583SeventhRow
import AFTD.Kb.Tcs.Op3583SeventhRowDiagonal
import AFTD.Kb.Tcs.Op3583AngleSquare
import AFTD.Kb.Tcs.Op3583RadialPos
import AFTD.Kb.Tcs.Op3583SeventhPairedPositivity
import AFTD.Kb.Tcs.Op3583Angle
import AFTD.Kb.Tcs.Op3583Radial

/-!
# op3583_seventh_row_pair

Topic: combinatorics   Node: 4fe568486cb5

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 with d = 8 and p = 7, using the paired identity and the angular polynomial from Section 4.4.

The two opposite rows at positive radii have nonnegative sum at every angular argument in [−1,1]. A zero sum requires equal radii.
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem op3583_seventh_row_pair (r s u : ℝ) (hr : 0 < r) (hs : 0 < s) (hu : |u| ≤ 1) :
    0 ≤ op3583_seventh_row r s u + op3583_seventh_row s r u ∧
    (op3583_seventh_row r s u + op3583_seventh_row s r u = 0 → r = s) := by
  have hK : 0 ≤ 640/3*(1+u)*u^2*(u^2-1/4)^2 := by
    have : 0 ≤ 1+u := by linarith [(abs_le.mp hu).1]
    positivity
  by_cases h : r = s
  · subst s
    rw [op3583_seventh_row_diagonal r u hr]
    exact ⟨by positivity,fun _ => rfl⟩
  let X := (r+r⁻¹)/2
  let Y := (s+s⁻¹)/2
  have hx : 0 < X := by unfold X; positivity
  have hy : 0 < Y := by unfold Y; positivity
  let B := fun l => (op3583_radial l X-op3583_radial l Y)^2 /
    (op3583_radial l X*op3583_radial l Y)
  have hB : 0 < (r^7-s^7)^2/(r*s)^7 + ∑ l, op3583_angle l u * B l := by
    have he := op3583_seventh_paired_positivity r s u hr hs h hu
    dsimp only at he
    norm_num [Fin.sum_univ_succ,op3583_angle,B,op3583_radial,X,Y,add_assoc] at he ⊢
    exact he
  have hR : op3583_seventh_row r s u + op3583_seventh_row s r u =
      (r*s)^7 * ((r^7-s^7)^2/(r*s)^7 + ∑ l, op3583_angle l u * B l) +
      2*(r*s)^7 * (640/3*(1+u)*u^2*(u^2-1/4)^2) := by
    rw [← op3583_angle_square,mul_add,mul_div_cancel₀ _ (by positivity : (r*s)^7 ≠ 0)]
    have hsum : (∑ l, op3583_radial l X / op3583_radial l Y * op3583_angle l u) +
        (∑ l, op3583_radial l Y / op3583_radial l X * op3583_angle l u) =
        (∑ l, op3583_angle l u * B l) + 2 * ∑ l, op3583_angle l u := by
      rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro l _
      have hx' := op3583_radial_pos l hx
      have hy' := op3583_radial_pos l hy
      unfold B
      field_simp
      ring
    change s^14+(r*s)^7*(∑ l, op3583_radial l X / op3583_radial l Y * op3583_angle l u) +
      (r^14+(s*r)^7*(∑ l, op3583_radial l Y / op3583_radial l X * op3583_angle l u)) = _
    linear_combination (r*s)^7 * hsum
  rw [hR]
  have hp := mul_pos (by positivity : 0 < (r*s)^7) hB
  have hl := mul_nonneg (by positivity : 0 ≤ 2*(r*s)^7) hK
  exact ⟨by linarith,fun hh => by linarith⟩

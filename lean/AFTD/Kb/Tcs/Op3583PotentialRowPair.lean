import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583PotentialRowDiag
import AFTD.Kb.Tcs.Op3583PairedAngularCriterion
import AFTD.Kb.Tcs.Op3583RadialTermPos
import AFTD.Kb.Tcs.Op3583RadialTerm
import AFTD.Kb.Tcs.Op3583PotentialRow

/-!
# op3583_potential_row_pair

Topic: combinatorics   Node: 6b514e7cd026

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

If the angular values pass the Newton tests and the final value equals one, the two opposite rows have nonnegative sum at all positive radii. Equality requires identical radii.
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_potential_row_pair {p : ℕ} (hp : 2 ≤ p) {d : ℝ} (hd : 2 ≤ d)
    (w : ℕ → ℝ) (hw : w p = 1)
    (h : ∀ k ≤ p, 0 ≤ ∑ j ∈ range (p+1), w j *
      ∏ l ∈ range k, (((j:ℝ)-l)*(2*p+d-2-j-l)))
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    0 ≤ op3583_potential_row d p w r s + op3583_potential_row d p w s r ∧
    (op3583_potential_row d p w r s + op3583_potential_row d p w s r = 0 → r = s) := by
  have hk : 0 ≤ ∑ j ∈ range (p+1), w j := by simpa using h 0 (by omega)
  by_cases he : r = s
  · subst s
    rw [op3583_potential_row_diag hd p hw hr]
    exact ⟨by positivity,fun _ => rfl⟩
  let X := (r+r⁻¹)/2
  let Y := (s+s⁻¹)/2
  have hx : 1 ≤ X := by unfold X; field_simp; nlinarith [sq_nonneg (r-1)]
  have hy : 1 ≤ Y := by unfold Y; field_simp; nlinarith [sq_nonneg (s-1)]
  let G := op3583_radial_term d p
  let B := fun j => (G j X-G j Y)^2 / (G j X*G j Y)
  have hB : 0 < (r^p-s^p)^2/(r*s)^p + ∑ j ∈ range p, w j * B j :=
    op3583_paired_angular_criterion p hp d hd w hw h r s hr hs he
  have hsum : (∑ j ∈ range p, G j X / G j Y * w j) + (∑ j ∈ range p, G j Y / G j X * w j) =
      (∑ j ∈ range p, w j * B j) + 2 * ∑ j ∈ range p, w j := by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    have hx' : 0 < G j X := op3583_radial_term_pos hd (mem_range.mp hj).le hx
    have hy' : 0 < G j Y := op3583_radial_term_pos hd (mem_range.mp hj).le hy
    unfold B
    field_simp
    ring
  have hR : op3583_potential_row d p w r s + op3583_potential_row d p w s r =
      (r*s)^p * ((r^p-s^p)^2/(r*s)^p + ∑ j ∈ range p, w j * B j) +
      2*(r*s)^p * (∑ j ∈ range (p+1), w j) := by
    rw [sum_range_succ,hw,mul_add,mul_div_cancel₀ _ (by positivity : (r*s)^p ≠ 0)]
    change (s^p)^2+(r*s)^p*(∑ j ∈ range p, G j X / G j Y * w j) +
      ((r^p)^2+(s*r)^p*(∑ j ∈ range p, G j Y / G j X * w j)) = _
    simp only [mul_pow]
    linear_combination (r^p*s^p) * hsum
  rw [hR]
  have hpos := mul_pos (by positivity : 0 < (r*s)^p) hB
  have hnn := mul_nonneg (by positivity : 0 ≤ 2*(r*s)^p) hk
  exact ⟨by linarith,fun hh => by linarith⟩

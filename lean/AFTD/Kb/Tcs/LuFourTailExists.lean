import AFTD.Prelude
import AFTD.Kb.Tcs.C

/-!
# lu_four_tail_exists

Topic: graphs   Node: a0661bfebdc5

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

In any finite field of characteristic p ≥ 13 there are nonzero a,b,c,d satisfying ab+ad+cd−bc=0, b+d−a−c+1=0 and d−a+1=2ad.
-/

namespace LUWalk
variable {F : Type} [Field F]

theorem square_choices (F : Type) [Field F] [Finite F] :
    IsSquare (13 : F) ∨ IsSquare (37 : F) ∨ IsSquare (481 : F) := by
  classical
  let := Fintype.ofFinite F
  by_contra! hn
  obtain ⟨ha,hb,hc⟩ := hn
  have h := quadraticChar_neg_one_iff_not_isSquare.mpr hc
  rw [show (481 : F) = 13 * 37 by norm_num,map_mul,
    quadraticChar_neg_one_iff_not_isSquare.mpr ha,
    quadraticChar_neg_one_iff_not_isSquare.mpr hb] at h
  norm_num at h

theorem quartic_point (F : Type) [Field F] [Finite F] (p : ℕ) [CharP F p] (hp : 13 ≤ p) :
    ∃ i j y : F, i ≠ 0 ∧ j ≠ 0 ∧ i+j ≠ 0 ∧ i-j ≠ 0 ∧
      y^2 = i^4 - i^2*j^2 + j^4 := by
  have ne (n : ℕ) (h : 0 < n) (hn : n ≤ 11) : (n : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt h (by omega)
  have h1 : (1 : F) ≠ 0 := one_ne_zero
  have h2 : (2 : F) ≠ 0 := by simpa using ne 2 (by decide) (by decide)
  have h3 : (3 : F) ≠ 0 := by simpa using ne 3 (by decide) (by decide)
  have h5 : (5 : F) ≠ 0 := by simpa using ne 5 (by decide) (by decide)
  have h7 : (7 : F) ≠ 0 := by simpa using ne 7 (by decide) (by decide)
  have h8 : (8 : F) ≠ 0 := by simpa using ne 8 (by decide) (by decide)
  have h9 : (9 : F) ≠ 0 := by simpa using ne 9 (by decide) (by decide)
  have h11 : (11 : F) ≠ 0 := by simpa using ne 11 (by decide) (by decide)
  rcases square_choices F with ⟨x,hx⟩|⟨x,hx⟩|⟨x,hx⟩
  · refine ⟨1,2,x,h1,h2,?_,?_,?_⟩
    · convert h3 using 1; norm_num
    · norm_num
    · linear_combination -hx
  · refine ⟨2,9,13*x,h2,h9,?_,?_,?_⟩
    · convert h11 using 1; norm_num
    · rw [show (2:F)-9 = -7 by ring]; exact neg_ne_zero.mpr h7
    · linear_combination -169 * hx
  · refine ⟨3,5,x,h3,h5,?_,?_,?_⟩
    · convert h8 using 1; norm_num
    · rw [show (3:F)-5 = -2 by ring]; exact neg_ne_zero.mpr h2
    · linear_combination -hx

theorem from_point (h2 : (2:F) ≠ 0) (i j y : F) (hi : i ≠ 0) (hj : j ≠ 0)
    (hs : i+j ≠ 0) (hd : i-j ≠ 0) (hy : y^2 = i^4 - i^2*j^2 + j^4) :
    ∃ a b c d : F, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      a*b + a*d + c*d - b*c = 0 ∧ b+d-a-c+1 = 0 ∧ d-a+1 = 2*a*d := by
  have hb : j^2+y ≠ 0 := by
    intro e
    apply mul_ne_zero (pow_ne_zero 2 hi) (mul_ne_zero hd hs)
    linear_combination (y - j^2)*e - hy
  have hc : i^2+y ≠ 0 := by
    intro e
    apply mul_ne_zero (pow_ne_zero 2 hj) (mul_ne_zero hd hs)
    linear_combination hy - (y - i^2)*e
  refine ⟨(i+j)/(2*i), (j^2+y)/(2*i*j), (i^2+y)/(2*i*j), (i-j)/(2*j),
    div_ne_zero hs (by positivity), div_ne_zero hb (by positivity),
    div_ne_zero hc (by positivity), div_ne_zero hd (by positivity), ?_, ?_, ?_⟩
  · field_simp
    linear_combination -hy
  · field_simp; ring
  · field_simp; ring
end LUWalk

theorem lu_four_tail_exists (F : Type) [Field F] [Finite F] (p : ℕ) [CharP F p] (hp : 13 ≤ p) :
    ∃ a b c d : F, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      a*b + a*d + c*d - b*c = 0 ∧ b+d-a-c+1 = 0 ∧ d-a+1 = 2*a*d := by
  obtain ⟨i,j,y,hi,hj,hs,hd,hy⟩ := LUWalk.quartic_point F p hp
  have he : ((2:ℕ) : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  exact LUWalk.from_point (by simpa using he) i j y hi hj hs hd hy

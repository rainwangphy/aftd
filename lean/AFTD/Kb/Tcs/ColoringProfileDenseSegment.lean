import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileFactorBridge

/-!
# coloring_profile_dense_segment

Topic: information   Node: c081cfc03a88

Provenance: helper lemma. Two affine bounds for the continuous factor limit in OP-3937, arXiv:2612.27023, Conjecture VII.14.

If 0<q≤1 and g,D≥0, strict domination of (g+bD)q^(-b) by bC+L at 2 and B gives strict domination on the whole real interval [2,B].
-/

theorem coloring_profile_dense_segment {q b B C L g D : ℝ}
    (hq : 0 < q) (hq' : q ≤ 1) (hb : 2 ≤ b) (hb' : b ≤ B)
    (hg : 0 ≤ g) (hd : 0 ≤ D)
    (h2 : (g+2*D)*Real.exp (-(2*Real.log q)) < 2*C+L)
    (hB : (g+B*D)*Real.exp (-(B*Real.log q)) < B*C+L) :
    (g+b*D)*Real.exp (-(b*Real.log q)) < b*C+L := by
  rcases hb'.eq_or_lt with rfl|h
  · exact hB
  have h2B : 0 < B-2 := by linarith
  let x := (B-b)/(B-2)
  have hx : 0 < x := div_pos (sub_pos.mpr h) h2B
  have hy : 0 ≤ 1-x := sub_nonneg.mpr ((div_le_one h2B).mpr (by linarith))
  have e : x*2+(1-x)*B=b := by unfold x; field_simp; ring
  have he := convexOn_exp.2 (Set.mem_univ (-(2*Real.log q))) (Set.mem_univ (-(B*Real.log q)))
    hx.le hy (by ring)
  simp only [smul_eq_mul] at he
  rw [show x*(-(2*Real.log q))+(1-x)*(-(B*Real.log q)) = -(b*Real.log q)
    by rw [← e]; ring] at he
  have hlo := Real.log_nonpos hq.le hq'
  have hm : Real.exp (-(2*Real.log q)) ≤ Real.exp (-(B*Real.log q)) :=
    Real.exp_le_exp.mpr (by linarith only [mul_nonpos_of_nonneg_of_nonpos h2B.le hlo])
  have hb0 : 0 ≤ b := by linarith
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ g+b*D)) ?_
  have hmain := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h2 hx)
    (mul_le_mul_of_nonneg_left hB.le hy)
  rw [← e]
  linarith only [hmain, mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hx.le hy) hd)
    h2B.le) (sub_nonneg.mpr hm)]

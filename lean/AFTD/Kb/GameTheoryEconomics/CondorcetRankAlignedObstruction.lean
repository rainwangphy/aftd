import AFTD.Prelude
import AFTD.Tactic.NumBounds

/-!
# condorcet_rank_aligned_obstruction

Topic: social_choice   Node: fd98b059fd8b

Provenance: original. Related work: OP-4157, IN-2670. Independent rank-gate approach to condorcet_dimension_le_four. See state/campaigns/condorcet_four_tools/conjugate.md. Background on opposition in https://hexagonmath.org/pdf/2611.00898v1 and https://arxiv.org/abs/2506.22133.

Take positive x,y,z and real g in [.647725,.647735], h in [.79510,.79512]. Write q=1−.05/(h−g) and r=1−.05/(1−h). Suppose a≤q⁴, b≥0, a+b≤1, (h−g)b≤(1−h)r⁴, y≤a+(1−a−b)q+br, z≤r+(1−r)r⁴ and gx+(h−g)y+(1−h)z=.9. Then it is false that log g≤4(g log x+(h−g)log y+(1−h)log z).
-/

namespace RankAligned

lemma log_support {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    Real.log p ≤ Real.log a + (p-a)/a := by
  have H := Real.log_le_sub_one_of_pos (div_pos hp ha)
  rw [Real.log_div hp.ne' ha.ne'] at H
  rw [sub_div,div_self ha.ne']
  linarith only [H]

lemma loss {w p a b d : ℝ} (hw : 0 ≤ w) (hp : 0 < p) (ha : 0 < a) (hb : 0 < b)
    (ab : b ≤ a) (pb : p ≤ b) (dw : d ≤ w) :
    w*Real.log p ≤ w*(Real.log a+(p-a)/a)+d*(Real.log (b/a)+1-b/a) := by
  have H := log_support hb hp
  have R : (p-b)/b ≤ (p-b)/a := by
    rw [div_le_div_iff₀ hb ha]
    exact mul_le_mul_of_nonpos_left ab (sub_nonpos.mpr pb)
  have D := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have E := mul_le_mul_of_nonpos_right dw
    (show Real.log (b/a)+1-b/a ≤ 0 by linarith only [D])
  have F : Real.log p ≤ (Real.log a+(p-a)/a)+(Real.log (b/a)+1-b/a) := by
    rw [Real.log_div hb.ne' ha.ne',sub_div,div_self ha.ne']
    rw [sub_div p b a] at R
    linarith only [H,R]
  linarith only [mul_le_mul_of_nonneg_left F hw,E]

lemma budget {x y z g h : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (g0 : 0.647725 ≤ g) (g1 : g ≤ 0.647735)
    (h0 : 0.79510 ≤ h) (h1 : h ≤ 0.79512)
    (py : y ≤ 0.7688) (pz : z ≤ 0.8358)
    (mass : g*x+(h-g)*y+(1-h)*z=0.9) :
    g*Real.log x+(h-g)*Real.log y+(1-h)*Real.log z < Real.log g/4 := by
  have A : 0 < (0.9503:ℝ) := by norm_num
  have X := mul_le_mul_of_nonneg_left (log_support A hx) (show 0 ≤ g by linarith)
  have Y := loss (d:=0.147365) (w:=h-g) (by linarith) hy A (by norm_num)
    (by norm_num) py (by linarith)
  have Z := loss (d:=0.20488) (w:=1-h) (by linarith) hz A (by norm_num)
    (by norm_num) pz (by linarith)
  have K : Real.log 0.9503+0.9/0.9503-1+
      0.147365*(Real.log (0.7688/0.9503)+1-0.7688/0.9503)+
      0.20488*(Real.log (0.8358/0.9503)+1-0.8358/0.9503) <
      Real.log 0.647725/4 := by num_ineq
  have L := Real.log_le_log (by norm_num) g0
  ring_nf at X Y Z K mass L ⊢
  linarith only [X,Y,Z,K,L,mass]

end RankAligned

theorem condorcet_rank_aligned_obstruction (x y z g h q r a b : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (g0 : 0.647725 ≤ g) (g1 : g ≤ 0.647735)
    (h0 : 0.79510 ≤ h) (h1 : h ≤ 0.79512)
    (hq : q=1-0.05/(h-g)) (hr : r=1-0.05/(1-h))
    (ha : a ≤ q^4) (hb : 0 ≤ b) (hab : a+b ≤ 1)
    (remain : (h-g)*b ≤ (1-h)*r^4)
    (py : y ≤ a+(1-a-b)*q+b*r) (pz : z ≤ r+(1-r)*r^4)
    (mass : g*x+(h-g)*y+(1-h)*z=0.9) :
    ¬ (Real.log g ≤ 4*(g*Real.log x+(h-g)*Real.log y+(1-h)*Real.log z)) := by
  have gh : 0 < h-g := by linarith
  have oh : 0 < 1-h := by linarith
  have Q : q ≤ 0.6608 := by
    rw [hq, sub_le_comm, le_div_iff₀ gh]
    linarith only [g0,h1]
  have q0 : 0 ≤ q := by rw [hq,sub_nonneg,div_le_iff₀ gh]; linarith
  have R : r ≤ 0.756 := by
    rw [hr, sub_le_comm, le_div_iff₀ oh]
    linarith only [h0]
  have r0 : 0 ≤ r := by rw [hr,sub_nonneg,div_le_iff₀ oh]; linarith
  have R4 := pow_le_pow_left₀ r0 R 4
  have A := ha.trans (pow_le_pow_left₀ q0 Q 4)
  have B : 0.147365*b ≤ 0.2049*0.756^4 := by
    exact (mul_le_mul_of_nonneg_right (by linarith : (0.147365:ℝ) ≤ h-g) hb).trans
      (remain.trans (mul_le_mul (by linarith) R4 (by positivity) (by norm_num)))
  have Y : y ≤ 0.7688 := by
    linarith only [A,B,py,mul_le_mul_of_nonneg_left R hb,
      mul_le_mul_of_nonneg_left Q (show 0 ≤ 1-a-b by linarith)]
  have Z : z ≤ 0.8358 := by
    linarith only [pz,R,mul_le_mul_of_nonneg_left R4 (show 0 ≤ 1-r by linarith)]
  linarith only [RankAligned.budget hx hy hz g0 g1 h0 h1 Y Z mass]

import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583RadialRec
import AFTD.Kb.Tcs.Op3583RadialTerm

/-!
# op4040_contracted_propagator_obstruction

Topic: combinatorics   Node: 7b0790c8af71

Provenance: helper lemma. OP-4040, IN-2827. The x proposal of experiment 73119 in the mixed radial route for constant distance potentials related to arXiv:2612.17520. At log radii x<y it multiplies the difference of the log mode values by log(cosh(3(y−x)))/(3(y−x)) before exponentiating. This is an obstruction to a proposed multiplier only. Exact witness in experiment 80098.

Take dimension and strength three, angular degree one and three radii 1, 16, 65536. Let G(r)=((r+1/r)/2)²+1/5, the monic radial mode of index two. Form a symmetric matrix with diagonal one and, for r<s, entry ((t+1/t)/2) raised to log(G(s)/G(r))/log(t), where t=(s/r)³. There is a real triple orthogonal to the three G values on which this matrix has strictly positive quadratic form.
-/

set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
namespace ShellContract
noncomputable section

def res (s m : ℝ) : ℝ := ((1 + (1/s)^2)/2) ^ (Real.log m / Real.log s)

lemma separate {s m : ℝ} (hs : 1 < s) (hm : 0 < m) :
    ((s + 1/s)/2) ^ (Real.log m / Real.log s) = m * res s m := by
  have hp := lt_trans zero_lt_one hs
  have eq : (s + 1/s)/2 = s * ((1 + (1/s)^2)/2) := by
    field_simp
  unfold res
  rw [eq,Real.mul_rpow hp.le (by positivity),Real.rpow_def_of_pos hp,
    mul_div_cancel₀ _ (Real.log_pos hs).ne',Real.exp_log hm]

lemma low {s m : ℝ} (hs : 1 < s) (hm : 0 < m) (h : m^2 ≤ s)
    (hb : (1 + (1/s)^2)/2 ≤ 1) : 7/10 ≤ res s m := by
  let b := (1 + (1/s)^2)/2
  have bp : 0 < b := by unfold b; positivity
  have e : Real.log m / Real.log s ≤ 1/2 := by
    apply (div_le_iff₀ (Real.log_pos hs)).mpr
    have q := Real.log_le_log (by positivity) h
    rw [Real.log_pow] at q
    norm_num at q
    linarith only [q]
  have c : (7/10 : ℝ)^2 ≤ b := by
    unfold b
    linarith only [sq_nonneg (1/s)]
  have q := Real.log_le_log (by norm_num) c
  rw [Real.log_pow] at q
  norm_num at q
  change 7/10 ≤ b ^ (Real.log m / Real.log s)
  rw [← Real.log_le_log_iff (by norm_num) (Real.rpow_pos_of_pos bp _),Real.log_rpow bp]
  linarith only [q,mul_le_mul_of_nonpos_right e (Real.log_nonpos bp.le hb)]

lemma high {s m : ℝ} (hs : 1 < s) (_hm : 0 < m) (h : s^3 ≤ m^5)
    (hb : (1 + (1/s)^2)/2 ≤ 1) (hc : ((1 + (1/s)^2)/2)^3 ≤ (2/3 : ℝ)^5) :
    res s m ≤ 2/3 := by
  let b := (1 + (1/s)^2)/2
  have bp : 0 < b := by unfold b; positivity
  have e : 3/5 ≤ Real.log m / Real.log s := by
    apply (le_div_iff₀ (Real.log_pos hs)).mpr
    have hp := lt_trans zero_lt_one hs
    have q := Real.log_le_log (by positivity) h
    rw [Real.log_pow,Real.log_pow] at q
    norm_num at q
    linarith only [q]
  have q := Real.log_le_log (pow_pos bp 3) hc
  rw [Real.log_pow,Real.log_pow] at q
  norm_num at q
  change b ^ (Real.log m / Real.log s) ≤ 2/3
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos bp _) (by norm_num),Real.log_rpow bp]
  linarith only [q,mul_le_mul_of_nonpos_right e (Real.log_nonpos bp.le hb)]

lemma trivialBound {s m : ℝ} (hs : 1 < s) (hm : 1 ≤ m)
    (hb : (1 + (1/s)^2)/2 ≤ 1) : res s m ≤ 1 :=
  Real.rpow_le_one (by positivity) hb (div_nonneg (Real.log_nonneg hm) (Real.log_pos hs).le)

end
end ShellContract

open ShellContract

theorem op4040_contracted_propagator_obstruction :
    let G : ℝ → ℝ := fun r => op3583_radial_term 3 3 2 ((r + 1/r)/2)
    let K : ℝ → ℝ → ℝ := fun r s =>
      (((s/r)^3 + 1/((s/r)^3))/2) ^ (Real.log (G s / G r) / Real.log ((s/r)^3))
    ∃ u v w : ℝ, u * G 1 + v * G 16 + w * G 65536 = 0 ∧
      0 < u^2 + v^2 + w^2 +
        2 * (u*v*K 1 16 + u*w*K 1 65536 + v*w*K 16 65536) := by
  intro G K
  have recStep (k : ℕ) (b t : ℝ) : op3583_radial_rec (k+1) b t =
      ((b*t*(op3583_radial_rec k (b-2) t).1 - (t^2-1)*(op3583_radial_rec k (b-2) t).2) / (b-k),
        ((k:ℝ)+1)*(op3583_radial_rec k (b-2) t).1) := rfl
  have recZero (b t : ℝ) : op3583_radial_rec 0 b t = (1,0) := rfl
  have a : G 1 = 6/5 := by norm_num [G,op3583_radial_term,recStep,recZero]
  have b : G 16 = 331269/5120 := by norm_num [G,op3583_radial_term,recStep,recZero]
  have c : G 65536 = 92233720428677300229/85899345920 := by
    norm_num [G,op3583_radial_term,recStep,recZero]
  have h12 : (7/10)*(G 16 / G 1) ≤ K 1 16 := by
    have pos : 0 < G 16 / G 1 := by rw [a,b]; norm_num
    unfold K
    rw [separate (s:=((16:ℝ)/1)^3) (by norm_num) pos,mul_comm (7/10 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ pos.le
    exact low (by norm_num) pos (by rw [a,b]; norm_num) (by norm_num)
  have h13 : K 1 65536 ≤ (G 65536 / G 1)*(2/3) := by
    have pos : 0 < G 65536 / G 1 := by rw [a,c]; norm_num
    unfold K
    rw [separate (s:=((65536:ℝ)/1)^3) (by norm_num) pos]
    apply mul_le_mul_of_nonneg_left _ pos.le
    exact high (by norm_num) pos (by rw [a,c]; norm_num) (by norm_num) (by norm_num)
  have h23 : K 16 65536 ≤ G 65536 / G 16 := by
    have big : 1 ≤ G 65536 / G 16 := by rw [b,c]; norm_num
    have pos := lt_of_lt_of_le zero_lt_one big
    unfold K
    rw [separate (s:=((65536:ℝ)/16)^3) (by norm_num) pos]
    exact mul_le_of_le_one_right pos.le (trivialBound (by norm_num) big (by norm_num))
  refine ⟨1/G 1,32/G 16,-33/G 65536,?_,?_⟩
  · rw [a,b,c]
    norm_num
  rw [a,b] at h12
  rw [a,c] at h13
  rw [b,c] at h23
  rw [a,b,c]
  linarith only [h12,h13,h23]

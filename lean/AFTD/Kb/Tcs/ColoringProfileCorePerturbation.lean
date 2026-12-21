import AFTD.Prelude
import AFTD.Tactic.NumBounds

/-!
# coloring_profile_core_perturbation

Topic: information   Node: bac3f9812d3d

Provenance: helper lemma. Scalar certificate for coloring_profile_shared_budget toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

For a natural n≥3 and real numbers 0<s≤1, M>0 and h, suppose 256(n+1)²M≤1, h≤s^(n+1) and h+8M≤(s+8M)^(n+1). Then both s^(n−2)(s+M)/2 and (s+M)/n are strictly smaller than (s^n(s+M)−h)/M.
-/

namespace ColoringSmall

lemma difference (n : ℕ) {s x : ℝ} (hs : 0 ≤ s) (hx : s ≤ x) :
    x^(n+1)-s^(n+1) ≤ (x-s)*((n+1 : ℝ)*x^n) := by
  have hx' := hs.trans hx
  have hd := sub_nonneg.mpr hx
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left ih hx'
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hx (n+1)) hd
    push_cast
    rw [pow_succ _ (n+1),pow_succ s (n+1)]
    rw [pow_succ x n] at *
    linarith only [h,hh]

lemma decay (n : ℕ) (hn : 3 ≤ n) :
    ((n : ℝ)+1)*(3/5)^n < 9/10 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    push_cast
    rw [pow_succ]
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [ih,mul_nonneg (show (0 : ℝ) ≤ (n : ℝ)-3 by linarith)
      (show (0 : ℝ) ≤ (3/5)^n by positivity),show (0 : ℝ) ≤ (3/5)^n by positivity]

lemma near_one (n : ℕ) (hn : 3 ≤ n) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hh : 1-5/4/((n : ℝ)+1) ≤ s) : (11/10)*s ≤ n*s^n := by
  rcases hn.eq_or_lt with he|hn
  · subst n
    norm_num at hh ⊢
    have h1 : 11/10 ≤ 3*s^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h1 hs.le]
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  have hh' := (le_div_iff₀ (by positivity : 0 < (n : ℝ)+1)).mp
    (show 1-s ≤ 5/4/((n : ℝ)+1) by linarith only [hh])
  have h1 : ((n : ℝ)-1)*(1-s)/s ≤ 5/4 := by
    rw [div_le_iff₀ hs]
    nlinarith only [hh',hs']
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv] at h2
  have h3 : -(5/4) ≤ ((n : ℝ)-1)*Real.log s := by
    have hh2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (n : ℝ)-1 by linarith)
    rw [show ((n : ℝ)-1)*(1-s)/s = ((n : ℝ)-1)*(s⁻¹-1) by field_simp] at h1
    linarith only [h1,hh2]
  have h4 : (11/40 : ℝ) ≤ Real.exp (-(5/4)) := by num_ineq
  have h5 := h4.trans (Real.exp_le_exp.mpr h3)
  rw [sub_mul,one_mul,Real.exp_sub,Real.exp_nat_mul,Real.exp_log hs,le_div_iff₀ hs] at h5
  linarith only [h5,mul_le_mul_of_nonneg_right hn' (show 0 ≤ s^n by positivity)]

end ColoringSmall

theorem coloring_profile_core_perturbation (n : ℕ) (hn : 3 ≤ n) (s M h : ℝ)
    (hs : 0 < s) (hs' : s ≤ 1) (hM : 0 < M)
    (htiny : 256*((n : ℝ)+1)^2*M ≤ 1)
    (hcore : h ≤ s^(n+1)) (hstep : h+8*M ≤ (s+8*M)^(n+1)) :
    max (s^(n-2)*(s+M)/2) ((s+M)/n) < (s^n*(s+M)-h)/M := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have ht : (4 : ℝ) ≤ n+1 := by linarith
  have hM1 : M ≤ 1/4096 := by
    have h1 : (16 : ℝ) ≤ ((n : ℝ)+1)^2 := by nlinarith
    linarith only [htiny,mul_le_mul_of_nonneg_right h1 hM.le]
  let E := (s^n*(s+M)-h)/M
  have hE : s^n ≤ E := by
    rw [pow_succ] at hcore
    exact (le_div_iff₀ hM).mpr (by linarith only [hcore])
  let x := s+8*M
  have hx : 0 < x := by unfold x; positivity
  have hder : 8+s^n-E ≤ 8*((n : ℝ)+1)*x^n := by
    have h1 := ColoringSmall.difference n hs.le (show s ≤ x by unfold x; linarith)
    have h2 : E*M = s^n*(s+M)-h := div_mul_cancel₀ _ hM.ne'
    apply le_of_mul_le_mul_right _ hM
    change h+8*M ≤ x^(n+1) at hstep
    rw [show x-s = 8*M by unfold x; ring] at h1
    rw [pow_succ s n] at h1
    linarith only [h1,hstep,h2]
  by_contra! hbad
  have he : E ≤ max (s^(n-2)*(s+M)/2) ((s+M)/n) := hbad
  have he' : E ≤ 4/5 := by
    apply he.trans
    apply max_le
    · linarith only [mul_le_mul_of_nonneg_right
        (show s^(n-2) ≤ 1 from pow_le_one₀ hs.le hs') (show 0 ≤ s+M by positivity),hs',hM1]
    · rw [div_le_iff₀ hn0]
      linarith
  have h59 : 59/100 < s := by
    by_contra! hnots
    have hx' : x ≤ 3/5 := by unfold x; linarith only [hnots,hM1]
    have hsmall := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hx' n)
      (show 0 ≤ (n : ℝ)+1 by positivity)).trans_lt (ColoringSmall.decay n hn)
    linarith only [hder,he',hsmall,show 0 ≤ s^n by positivity]
  have hb : E ≤ (s+M)/n := by
    rcases le_max_iff.mp he with h|h
    · have hsl : s+M < 2*s^2 := by nlinarith only [h59,hM1]
      have hh : s^(n-2)*s^2 = s^n := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
      linarith only [hE,h,hh,mul_lt_mul_of_pos_left hsl (show 0 < s^(n-2) by positivity)]
    · exact h
  have h8 : 1-(s+M)/(8*(n : ℝ)) ≤ ((n : ℝ)+1)*x^n := by
    rw [show (s+M)/(8*(n : ℝ)) = (s+M)/n/8 by ring]
    linarith only [hder,hb,show 0 ≤ s^n by positivity]
  have hlo : (1-1/(16*((n : ℝ)+1)))*x^n ≤ s^n := by
    have h1 : -2 ≤ -(8*M/x) := by
      have h2 : 8*M/x ≤ 1 := (div_le_one hx).mpr (by unfold x; linarith)
      linarith
    have h2 := one_add_mul_le_pow h1 n
    have h3 : 1-(1/(16*((n : ℝ)+1))) ≤ 1+(n : ℝ)* -(8*M/x) := by
      have hd : (n : ℝ)*(8*M/x) ≤ 1/(16*((n : ℝ)+1)) := by
        rw [← mul_div_assoc,div_le_div_iff₀ hx (by positivity)]
        unfold x
        linarith only [htiny,h59,hM,mul_pos hn0 hM]
      linarith only [hd]
    have h4 := mul_le_mul_of_nonneg_right (h3.trans h2) (show 0 ≤ x^n by positivity)
    rwa [← mul_pow,show (1+ -(8*M/x))*x = s by
      rw [add_mul,one_mul,neg_mul,div_mul_cancel₀ _ hx.ne']; unfold x; ring] at h4
  have hnS : 1-5/4/((n : ℝ)+1) ≤ s := by
    have hU : 0 ≤ 1-1/(16*((n : ℝ)+1)) := sub_nonneg.mpr
      ((div_le_one (by positivity)).mpr (by linarith))
    have h8' := mul_le_mul_of_nonneg_left h8 (mul_nonneg hn0.le hU)
    have hlow : (n : ℝ)*((1-1/(16*((n : ℝ)+1)))*(1-(s+M)/(8*(n : ℝ)))) ≤
        ((n : ℝ)+1)*(s+M) := by
      have hh0 := (le_div_iff₀ hn0).mp (hE.trans hb)
      linarith only [h8',mul_le_mul_of_nonneg_left hlo (show 0 ≤ (n : ℝ)*((n : ℝ)+1) by positivity),
        mul_le_mul_of_nonneg_left hh0 (show 0 ≤ (n : ℝ)+1 by positivity)]
    have hlow' : (n : ℝ)-1/16-(s+M)/8 ≤ ((n : ℝ)+1)*(s+M) := by
      refine le_trans ?_ hlow
      field_simp
      nlinarith only [hn0,hs,hM,mul_pos hn0 hs,mul_pos hn0 hM]
    have hM2 : ((n : ℝ)+1)*M ≤ 1/256 := by
      have hc : (n : ℝ)+1 ≤ ((n : ℝ)+1)^2 := by nlinarith
      linarith only [htiny,mul_le_mul_of_nonneg_right hc hM.le]
    rw [sub_le_comm,le_div_iff₀ (by positivity)]
    linarith only [hlow',hs',hM1,hM2]
  have hl := ColoringSmall.near_one n hn hs hs' hnS
  linarith only [hl,(le_div_iff₀ hn0).mp (hE.trans hb),h59,hM1]

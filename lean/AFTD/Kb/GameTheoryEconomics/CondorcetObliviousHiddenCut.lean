import AFTD.Prelude

/-!
# condorcet_oblivious_hidden_cut

Topic: social_choice   Node: 2fae13f84d03

Provenance: helper lemma. OP-4157, IN-2930. Rank relaxation of the four-seat sampling question in state/campaigns/condorcet_oblivious_sampling_ceiling/hidden.md. Independent sampling motivation in https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666. For one-dimensional order couplings see https://arxiv.org/pdf/1602.05807#page=5. These statements concern rank distributions, without a claim of a common deterministic outsider.

Let t>0 satisfy 4t³=1 and take a natural number r between one and four. For all nonnegative reals u,v put d=(4−r)t/4. The quantity min(u,d)+w v, where w=0 for u≤d and w=1−d/u otherwise, is at most v^r u^(4−r)+3t/4.
-/

open Finset
set_option maxHeartbeats 3200000

theorem condorcet_oblivious_hidden_cut
    (t : ℝ) (ht : 0 < t) (hc : 4*t^3 = 1)
    (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 4)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let d := (4-(r:ℝ))*t/4
    min u d + (if u ≤ d then 0 else 1-d/u)*v ≤ v^r * u^(4-r) + 3*t/4 := by
  intro d
  have hd : d ≤ 3*t/4 := by
    have h : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
    unfold d
    nlinarith
  split_ifs with h
  · rw [min_eq_left h, zero_mul,add_zero]
    exact (h.trans hd).trans (le_add_of_nonneg_left (by positivity))
  rw [min_eq_right (le_of_not_ge h)]
  have hu' : 0 < u := by
    have h4 : (r:ℝ) ≤ 4 := by exact_mod_cast hr'
    have h0 : 0 ≤ d := div_nonneg (mul_nonneg (by linarith) ht.le) (by norm_num)
    exact lt_of_le_of_lt h0 (lt_of_not_ge h)
  have f (x : ℝ) (hx : 0 ≤ x) : x - 3*t/4 ≤ x^4 := by
    have q := mul_nonneg (sq_nonneg (x-t))
      (show 0 ≤ x^2+2*x*t+3*t^2 from by positivity)
    linarith only [q,congrArg (fun z : ℝ => z*(x-3*t/4)) hc]
  apply le_of_mul_le_mul_left _ hu'
  have id : u*(1-d/u)*v = (u-d)*v := by field_simp
  rw [mul_add, ← mul_assoc, id]
  unfold d
  interval_cases r
  · norm_num
    linarith only [mul_le_mul_of_nonneg_right (f u hu) hv]
  · norm_num
    have q := mul_nonneg (sq_nonneg (u-t)) hv
    have s := mul_nonneg (sq_nonneg (u*v-t^2)) (show 0 ≤ 2*t*u by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
    linarith only [s, q, congrArg (fun z : ℝ => z*(u^2*v-u*t^2/2)) hc]
  · norm_num
    have q : 0 ≤ 4*u^2*v^3-(4*u-t)*v+2*u*t := by
      by_cases sm : 2*v ≤ t
      · linarith only [mul_le_mul_of_nonneg_left sm hu, mul_nonneg ht.le hv,
          show 0 ≤ u^2*v^3 by positivity]
      have pv : 0 < v := by linarith
      have z : 0 ≤ v^2+2*t*v-t^2 := by nlinarith
      have e : (4*v^3)*(4*u^2*v^3-(4*u-t)*v+2*u*t) =
          (4*u*v^3-(2*v-t))^2+4*t*(v-t)^2*(v^2+2*t*v-t^2) := by
        linarith only [congrArg (fun w : ℝ => w*(2*v-t)^2) hc]
      apply nonneg_of_mul_nonneg_right _ (show 0 < 4*v^3 by positivity)
      rw [e]
      positivity
    linarith only [q]
  · norm_num
    linarith only [mul_le_mul_of_nonneg_left (f v hv) hu]

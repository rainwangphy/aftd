import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583DdMul
import AFTD.Kb.Tcs.Op3583DdHasDerivAt
import AFTD.Kb.Tcs.Op3583DdStep
import AFTD.Kb.Tcs.Op3583Dd

/-!
# op3583_radial_slope_sign

Topic: combinatorics   Node: b85bb606752c

Provenance: helper lemma. Helper for a sufficient condition for the sign in arXiv:2612.17520, equations (5) and (6), towards OP-3583.

Suppose increasing nodes x_j occur as parameters in the displayed differential equation for y_j on t > 1, with 0 ≤ y_j(t) ≤ j/t and b ≥ 2p−1. All consecutive divided differences of y in the node parameter are nonnegative.
-/

open Finset Filter Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem op3583_radial_slope_sign (x : ℕ → ℝ) (p : ℕ)
    (hx : ∀ i j, i < j → j ≤ p → x i < x j)
    (b : ℝ) (hb : 2*(p : ℝ)-1 ≤ b) (y : ℝ → ℕ → ℝ)
    (hy : ∀ t > 1, ∀ j ≤ p, 0 ≤ y t j ∧ y t j ≤ (j : ℝ)/t)
    (hode : ∀ t > 1, ∀ j ≤ p, HasDerivAt (fun u => y u j)
      (b*t/(t^2-1)*y t j - y t j*y t j - (t^2-1)⁻¹*x j) t)
    (n i : ℕ) (h : i+n ≤ p) (t : ℝ) (ht : 1 < t) :
    0 ≤ op3583_dd x n i (y t) := by
  have lim (n i : ℕ) (hn : i+n ≤ p) :
      Tendsto (fun s => op3583_dd x n i (y s)) atTop (𝓝 0) := by
    induction n generalizing i with
    | zero =>
      change Tendsto (fun s => y s i) atTop (𝓝 0)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_id.const_div_atTop (i : ℝ))
        ((eventually_gt_atTop (1:ℝ)).mono fun s hs => (hy s hs i hn).1)
        ((eventually_gt_atTop (1:ℝ)).mono fun s hs => (hy s hs i hn).2)
    | succ n ih =>
      have hlim := ((ih (i+1) (by omega)).sub (ih i (by omega))).const_mul (x (i+n+1)-x i)⁻¹
      rw [sub_self,mul_zero] at hlim
      exact hlim
  have dx (n i : ℕ) (hn : i+n+1 ≤ p) :
      op3583_dd x (n+1) i x = if n=0 then 1 else 0 := by
    apply mul_right_cancel₀ (sub_pos.mpr (hx i (i+n+1) (by omega) hn)).ne'
    rw [op3583_dd_step x p hx _ _ _ hn]
    induction n generalizing i with
    | zero => simp [op3583_dd]
    | succ n ih =>
      have hh (j : ℕ) (hj : j+n+1 ≤ p) :
          op3583_dd x (n+1) j x = if n=0 then 1 else 0 := by
        apply mul_right_cancel₀ (sub_pos.mpr (hx j (j+n+1) (by omega) hj)).ne'
        rw [op3583_dd_step x p hx _ _ _ hj,ih j hj]
      rw [hh (i+1) (by omega),hh i (by omega),sub_self,if_neg (by omega),zero_mul]
  induction n using Nat.strong_induction_on generalizing i t with
  | h n ih =>
    cases n with
    | zero => exact (hy t ht i h).1
    | succ n =>
      let z := fun u => op3583_dd x (n+1) i (y u)
      let v := fun (u : ℝ) =>
        (b*u/(u^2-1)) • (y u) - (y u * y u) - (u^2-1)⁻¹ • x
      let dz := fun u => op3583_dd x (n+1) i (v u)
      have hd (u : ℝ) (hu : 1 < u) : HasDerivAt z (dz u) u :=
        op3583_dd_hasDerivAt x y (v u) p u (hode u hu) i (n+1) h
      have neg (u : ℝ) (hu : 1 < u) (hz : z u < 0) : dz u < 0 := by
        have hp : 0 < u := by linarith
        have hq : 0 < u^2-1 := by nlinarith
        have hh : y u i + y u (i+(n+1)) < b*u/(u^2-1) := by
          have hi : (i : ℝ)+1 ≤ p := by exact_mod_cast (show i+1 ≤ p by omega)
          have hj : ((i+(n+1) : ℕ) : ℝ) ≤ p := by exact_mod_cast h
          have hpp : 1 ≤ (p : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) i]
          have hb' : 0 < b := by linarith
          apply lt_of_le_of_lt (add_le_add (hy u hu i (by omega)).2 (hy u hu _ h).2)
          rw [← add_div]
          apply lt_of_le_of_lt (div_le_div_of_nonneg_right (show (i : ℝ)+↑(i+(n+1)) ≤ b
            by linarith) hp.le)
          rw [div_lt_div_iff₀ hp hq]
          nlinarith
        let w := fun k => op3583_dd x k i (y u) * op3583_dd x (n+1-k) (i+k) (y u)
        have low : (y u i + y u (i+(n+1))) * z u ≤
            op3583_dd x (n+1) i (y u * y u) := by
          change _ ≤ op3583_dd x (n+1) i (fun l => y u l*y u l)
          rw [op3583_dd_mul x p hx _ _ i (n+1) h]
          change _ ≤ ∑ k ∈ range (n+1+1), w k
          rw [sum_range_succ, sum_range_succ']
          have hm : 0 ≤ ∑ k ∈ range n, w (k+1) := by
            apply sum_nonneg
            intro k hk
            have hk' := mem_range.mp hk
            exact mul_nonneg (ih (k+1) (by omega) i (by omega) u hu)
              (ih (n+1-(k+1)) (by omega) (i+(k+1)) (by omega) u hu)
          have h0 : w 0 = y u i * z u := by rfl
          have h1 : w (n+1) = z u * y u (i+(n+1)) := by
            unfold w; rw [Nat.sub_self]; rfl
          rw [h0,h1]
          nlinarith
        unfold dz v
        rw [map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
        have hn : 0 ≤ op3583_dd x (n+1) i x := by
          rw [dx n i (by omega)]; split <;> norm_num
        have hs := mul_nonneg (inv_nonneg.mpr hq.le) hn
        have lt := mul_lt_mul_of_neg_right hh hz
        unfold z at lt low
        linarith
      by_contra! ht'
      have hn : z t < 0 := ht'
      obtain ⟨s,hs,hts⟩ := (( (lim (n+1) i h).eventually (lt_mem_nhds hn)).and
        (eventually_ge_atTop t)).exists
      have hle : z s ≤ z t :=
        image_le_of_deriv_right_lt_deriv_boundary (f := z) (f' := dz) (a := t) (b := s)
          (fun u hu => (hd u (ht.trans_le hu.1)).continuousAt.continuousWithinAt)
          (fun u hu => (hd u (ht.trans_le hu.1)).hasDerivWithinAt)
          (B := fun _ => z t) (B' := fun _ => 0) le_rfl
          (fun u => hasDerivAt_const u (z t))
          (fun u hu he => neg u (ht.trans_le hu.1) (he.trans_lt hn)) ⟨hts,le_rfl⟩
      exact (not_lt.mpr hle) hs

import AFTD.Prelude

/-!
# balanced_chain_trial_scale

Topic: combinatorics   Node: 93e7760e0929

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

For each natural H and sufficiently large D at most Hd, some positive integer L satisfies 64L ≤ d and (16D)² 7^L ≤ 8^L. For any w with w² ≤ 16D it also satisfies H(64wL+1) ≤ D.
-/

set_option maxHeartbeats 1600000 in
theorem balanced_chain_trial_scale (H : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ (d D : ℕ), M ≤ D → D ≤ H*d →
      ∃ L : ℕ, 0 < L ∧ 64*1*L ≤ d ∧ (16*D)^2 * 7^L ≤ 8^L ∧
        ∀ w : ℕ, w*w ≤ 16*D → H*(2*w*(32*L) + 1) ≤ D := by
  have lim := tendsto_pow_const_mul_const_pow_of_lt_one 8
    (show (0 : ℝ) ≤ 7/8 by norm_num) (by norm_num)
  obtain ⟨t,ht⟩ := Filter.eventually_atTop.mp
    (lim.eventually (gt_mem_nhds (show (0 : ℝ) < 1/65536 by norm_num)))
  let K := t + 1025*H + 1
  have kp : 0 < K := Nat.succ_pos _
  refine ⟨K^4, pow_pos kp _, ?_⟩
  intro d D lower upper
  let L := Nat.sqrt (Nat.sqrt D)
  have kl : K ≤ L := by
    apply Nat.le_sqrt'.mpr
    apply Nat.le_sqrt'.mpr
    rw [← pow_mul]
    exact lower
  have lp : 0 < L := kp.trans_le kl
  have hl : L^4 ≤ D := by
    rw [show L^4 = (L^2)^2 by ring]
    exact Nat.le_sqrt'.mp (Nat.le_sqrt'.mp (show L ≤ Nat.sqrt (Nat.sqrt D) from le_rfl))
  have hu : D ≤ 16*L^4 := by
    have h : D < ((L+1)^2)^2 :=
      Nat.sqrt_lt'.mp (Nat.sqrt_lt'.mp (show Nat.sqrt (Nat.sqrt D) < L+1 from Nat.lt_succ_self _))
    calc
      _ ≤ ((L+1)^2)^2 := h.le
      _ ≤ ((2*L)^2)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) 2) 2
      _ = _ := by ring
  have hp : 0 < H := by
    by_contra! z
    have eq : H = 0 := by omega
    rw [eq,zero_mul] at upper
    have := pow_pos kp 4
    omega
  have large : 1025*H ≤ L := by unfold K at kl; omega
  have cub : L ≤ L^3 := Nat.le_self_pow (by decide) L
  have one : 1 ≤ L^3 := lp.trans_le cub
  refine ⟨L,lp,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hp
    calc
      H*(64*1*L) = 64*H*L := by ring
      _ ≤ L*L^3 := Nat.mul_le_mul (by omega) cub
      _ = L^4 := by ring
      _ ≤ _ := hl.trans upper
  · have tl : t ≤ L := by unfold K at kl; omega
    have small : (L : ℝ)^8 * (7/8 : ℝ)^L < 1/65536 := ht L tl
    rw [div_pow,← mul_div_assoc] at small
    have bound := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < 8^L)
      (by norm_num : (0 : ℝ) < 65536)).mp small
    have natBound : (L^8 * 7^L) * 65536 ≤ 1 * 8^L := by
      exact_mod_cast bound.le
    calc
      _ ≤ (16*(16*L^4))^2 * 7^L := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hu) 2)
      _ = (L^8 * 7^L) * 65536 := by ring
      _ ≤ 1 * 8^L := natBound
      _ = _ := one_mul _
  · intro w hw
    have wl : w ≤ 16 * L^2 := by
      apply Nat.mul_self_le_mul_self_iff.mp
      calc
        _ ≤ 16 * D := hw
        _ ≤ 16 * (16*L^4) := Nat.mul_le_mul_left _ hu
        _ = _ := by ring
    calc
      _ ≤ H*(2*(16 * L^2)*(32*L) + L^3) :=
        Nat.mul_le_mul_left H (Nat.add_le_add
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ wl)) one)
      _ = 1025*H*L^3 := by ring
      _ ≤ L*L^3 := Nat.mul_le_mul_right _ large
      _ = L^4 := by ring
      _ ≤ D := hl

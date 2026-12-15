import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583Pack
import AFTD.Kb.Tcs.Op3583SmallDigits
import AFTD.Kb.Tcs.Op3583GuardBits

/-!
# op3583_pack_compare

Topic: combinatorics   Node: 628e74ad3de2

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Section 4.4, the sign of the paired contribution for the 240-point bound in dimension eight.

Two packed polynomials in nonnegative variables with the stated degree and mass bounds are ordered in value if their codes are ordered, the larger fits in M slots and the difference has clear guard bits.
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem op3583_pack_compare {x y z v w : ℝ} {a b p m c d q n : ℕ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : op3583_pack x y z a b v p m) (h' : op3583_pack x y z c d w q n)
    (hd : a < 8 ∧ b < 40 ∧ c < 8 ∧ d < 40)
    (hm : m < 2^159 ∧ n < 2^159)
    (M s : ℕ) (hms : s*(2^160-1) = 2^159*((2^160)^M-1))
    (hsize : p < (2^160)^M) (hle : q ≤ p) (hbit : (p-q) &&& s = 0) : w ≤ v := by
  classical
  let B : ℕ := 2^160
  let f := fun l : ℕ => x^(l%8) * y^(l/8%40) * z^(l/320)
  have decode (i j k : ℕ) (hi : i < 8) (hj : j < 40) :
      x^i*y^j*z^k = f (i+8*j+320*k) := by
    unfold f
    rw [show (i+8*j+320*k)%8 = i by omega,show (i+8*j+320*k)/8%40 = j by omega,
      show (i+8*j+320*k)/320 = k by omega]
  have expand {a b : ℕ} {v : ℝ} {p m : ℕ}
      (h : op3583_pack x y z a b v p m) (ha : a < 8) (hb : b < 40) (hpm : p < B^M)
      (hm : m < 2^159) :
      v = ∑ l ∈ range M, (((p % B^(l+1) / B^l : ℕ) : ℝ) * f l) ∧
      ∀ l : ℕ, p % B^(l+1) < 2^159 * B^l := by
    obtain ⟨ι,I,i,j,k,hi,hj,hv,hp,hm'⟩ := h
    let g := fun t => i t+8*j t+320*k t
    have hgm (t : ι) (_ : t ∈ univ) : g t ∈ range M := by
      have hl : B^g t ≤ p := by
        rw [hp]
        exact single_le_sum (f := fun u => B^g u) (fun _ _ => Nat.zero_le _) (mem_univ t)
      exact mem_range.mpr (lt_of_not_ge fun hge =>
        (hl.trans_lt hpm).not_ge (Nat.pow_le_pow_right (by unfold B; decide) hge))
    have hh := op3583_small_digits g (hm' ▸ hm)
    constructor
    · rw [hv,hp,← sum_fiberwise_of_maps_to hgm]
      apply sum_congr rfl
      intro l _
      rw [(hh l).2,← nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro u hu
      rw [← (mem_filter.mp hu).2]
      exact decode _ _ _ ((hi u).trans_lt ha) ((hj u).trans_lt hb)
    · rw [hp]
      exact fun l => (hh l).1
  obtain ⟨hp,_⟩ := expand h hd.1 hd.2.1 hsize hm.1
  obtain ⟨hq,hq'⟩ := expand h' hd.2.2.1 hd.2.2.2 (hle.trans_lt hsize) hm.2
  rw [hp,hq]
  apply sum_le_sum
  intro l hl
  have hlow := op3583_guard_bits _ M s hms hbit l (mem_range.mp hl)
  have sumlt : q % B^(l+1) + (p-q) % B^(l+1) < B^(l+1) := by
    apply (Nat.add_lt_add (hq' l) hlow).trans_le
    rw [← add_mul,pow_succ' B]
    exact Nat.mul_le_mul_right _ (by unfold B; decide)
  have hs : q % B^(l+1) ≤ p % B^(l+1) := by
    conv_rhs => rw [← Nat.add_sub_of_le hle,Nat.add_mod,Nat.mod_eq_of_lt sumlt]
    exact Nat.le_add_right _ _
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.div_le_div_right hs)) (by unfold f; positivity)

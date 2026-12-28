import AFTD.Prelude

/-!
# balanced_chain_centered_grid

Topic: combinatorics   Node: 730784dd25b0

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The probability law uses centered coefficients on a net of states at each scale.

For natural C and q there is a positive natural D such that for all positive n and s a centered real grid of at least n/(D s^12) points has absolute values at most 1/(1024(q+1) 10^7(C+1) s^11) and gaps at least 2s/n.
-/

open Finset in
set_option maxHeartbeats 1100000 in
theorem balanced_chain_centered_grid (C q : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, 0 < n → ∀ s : ℕ, 0 < s →
      ∃ (u : ℕ) (v : Fin (u+1) → ℝ), n ≤ D*s^12*(u+1) ∧ (∑ j, v j) = 0 ∧
        (∀ j, |v j| * (s : ℝ)^11 * (10000000*((C:ℝ)+1)) ≤ 1/(1024*((q:ℝ)+1))) ∧
        ∀ i j, i ≠ j → (2:ℝ)*s ≤ n*|v i - v j| := by
  let D := 1024*(q+1)*(10000000*(C+1))
  refine ⟨D, by unfold D; positivity, ?_⟩
  intro n np s sp
  have hn : 0 < (n : ℝ) := by exact_mod_cast np
  have hs : 0 < (s : ℝ) := by exact_mod_cast sp
  let R := D*s^12
  have Rp : 0 < R := by unfold R D; positivity
  let u := n / R
  let v (i : Fin (u+1)) := ((2:ℝ)*i.val - u) * s / n
  refine ⟨u, v, ?_, ?_, ?_, ?_⟩
  · change n ≤ R*(n/R+1)
    have h := Nat.mod_lt n Rp
    have t := Nat.mod_add_div n R
    rw [mul_add, mul_one]
    omega
  · have rev (i : Fin (u+1)) : v i.rev = -v i := by
      have eq : (i.rev.val : ℝ) + i.val = u := by
        exact_mod_cast (show i.rev.val + i.val = u by rw [Fin.val_rev]; omega)
      unfold v
      rw [← eq]
      ring
    have hz := Equiv.sum_comp Fin.revPerm v
    simp only [Fin.revPerm_apply, rev, sum_neg_distrib] at hz
    linarith only [hz]
  · intro j
    have hbound : (u:ℝ) * (1024*((q:ℝ)+1)*(10000000*((C:ℝ)+1)) * (s:ℝ)^12) ≤ n := by
      exact_mod_cast (show u * (1024*(q+1)*(10000000*(C+1)) * s^12) ≤ n
        from Nat.div_mul_le_self n R)
    have hj : (j.val : ℝ) ≤ u := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
    have hb : |(2:ℝ)*j.val - u| ≤ u := by
      apply abs_le.mpr
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j.val]
    unfold v
    rw [abs_div, abs_mul, abs_of_pos hn, abs_of_pos hs]
    calc
      _ ≤ (u:ℝ) * s / n * (s : ℝ)^11 * (10000000*((C:ℝ)+1)) := by gcongr
      _ ≤ _ := by field_simp; linarith only [hbound]
  · intro i j ne
    have hg : (1:ℝ) ≤ |(i.val : ℝ) - j.val| := by
      rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => ne (Fin.ext e)) with h|h
      · have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
        exact le_trans (by linarith only [h']) (neg_le_abs _)
      · have h' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
        exact le_trans (by linarith only [h']) (le_abs_self _)
    have diff : v i - v j = (2:ℝ) * s * ((i.val : ℝ) - j.val) / n := by unfold v; ring
    rw [diff, abs_div, abs_mul, abs_of_pos hn, abs_of_pos (show (0:ℝ) < 2*s by positivity),
      mul_div_cancel₀ _ hn.ne']
    exact le_mul_of_one_le_right (by positivity) hg

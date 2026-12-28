import AFTD.Prelude
import AFTD.Tactic.NumBounds

/-!
# mms_many_label_bid_limit

Topic: fair_division   Node: eb8a49438632

Provenance: helper lemma. IN-3132, OP-4106. Limits the extension of the local price test of mms_half_winners_improved to k labels proposed for mms_half_winners_seven_ninths. See state/campaigns/mms_half_winners_seven_ninths.md.

For n at least 64, 1 ≤ k ≤ n, D nonnegative and discount fraction δ in [0,1/4], put q=(1−k/n)^(n−1), a(j)=(1−q)j/16 and p(j)=a(j)+min(a(j)/3,D). On any finite space with nonnegative weights let each of k level variables take values 0 through 16 with marginal cumulative weights q+a(j). For any nonnegative bids x, the weight of beating at least one price p strictly, minus the total bid C plus min(δC,D), plus the mean price (1−q) times the average of p(1) through p(16), is strictly less than 3(1+D)/4.
-/

set_option maxHeartbeats 1200000

theorem mms_many_label_bid_limit (n k : ℕ) (hn : 64 ≤ n) (hk : 0 < k) (hkn : k ≤ n)
    (D δ : ℝ) (hD : 0 ≤ D) (hd0 : 0 ≤ δ) (hd : δ ≤ 1/4) :
    let q := (1 - (k:ℝ)/n)^(n-1)
    let a (j : ℕ) := (1-q)*j/16
    let p (j : ℕ) := a j + min (a j/3) D
    ∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (Y : Ω → Fin k → ℕ),
      (∀ t, 0 ≤ w t) → (∀ t i, Y t i ≤ 16) →
      (∀ i j, j ≤ 16 → (∑ t, if Y t i ≤ j then w t else 0) = q + a j) →
      ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) →
      (∑ t, if ∃ i, p (Y t i) < x i then w t else 0) -
          ((∑ i, x i) - min (δ * ∑ i, x i) D) +
          (1-q)/16 * (∑ j ∈ Finset.range 16, p (j+1)) < 3/4 * (1+D) := by
  classical
  intro q a p Ω _ w Y hw hY law x hx
  have nr : (64:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith only [nr]
  have kn : (k:ℝ) ≤ n := by exact_mod_cast hkn
  have nn : 0 ≤ 1 - (k:ℝ)/n := sub_nonneg.mpr ((div_le_one np).mpr kn)
  have q0 : 0 ≤ q := pow_nonneg nn _
  have q1 : q ≤ 1 := pow_le_one₀ nn (by simp only [sub_le_self_iff]; positivity)
  have qa : q ≤ (3/8:ℝ)^k := by
    calc
      q ≤ Real.exp (-(k:ℝ)/n) ^ (n-1) := by
        apply pow_le_pow_left₀ nn
        simpa only [neg_div,sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-(k:ℝ)/n)
      _ ≤ Real.exp (-63/64) ^ k := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_sub (by omega : 1 ≤ n)]
        push_cast
        field_simp
        linarith only [nr]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by num_ineq) k
  have bound : (k:ℝ)*q + 85/144*(1-q)^2 < 3/4 := by
    rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with e|e|e
    · subst k
      norm_num at qa ⊢
      nlinarith only [qa, q0, mul_nonneg q0 (sub_nonneg.mpr qa)]
    · subst k
      norm_num at qa ⊢
      nlinarith only [qa, q0, mul_nonneg q0 (sub_nonneg.mpr qa)]
    have dec (r : ℕ) (hr : 3 ≤ r) : (r:ℝ)*(3/8:ℝ)^r ≤ 81/512 := by
      induction r, hr using Nat.le_induction with
      | base => norm_num
      | succ r h ih =>
        rw [pow_succ, Nat.cast_succ]
        have r3 : (3:ℝ) ≤ r := by exact_mod_cast h
        nlinarith only [ih, mul_le_mul_of_nonneg_right r3 (show 0 ≤ (3/8:ℝ)^r by positivity)]
    have b := (mul_le_mul_of_nonneg_left qa (Nat.cast_nonneg k)).trans (dec k e)
    nlinarith only [b, mul_nonneg q0 (sub_nonneg.mpr q1)]
  have pay (i : Fin k) :
      (∑ t, if p (Y t i) < x i then w t else 0) ≤ q + (x i - min (δ*x i) D) := by
    let S := (Finset.range 17).filter fun j => p j ≤ x i
    have ne : S.Nonempty := ⟨0, by simp [S,p,a,min_eq_left hD,hx]⟩
    let j := S.max' ne
    obtain ⟨hj,hp⟩ := Finset.mem_filter.mp (S.max'_mem ne)
    have j16 : j ≤ 16 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    refine le_trans ?_ ((law i j j16).le.trans (add_le_add le_rfl ?_))
    · apply Finset.sum_le_sum
      intro t _
      by_cases h : p (Y t i) < x i
      · have le : Y t i ≤ j := Finset.le_max' S _ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hY t i)),h.le⟩)
        simp only [if_pos h,if_pos le,le_refl]
      · simp only [if_neg h]
        split <;> first | exact hw _ | exact le_rfl
    · change a j + min (a j/3) D ≤ x i at hp
      rcases le_total (a j/3) D with h|h
      · rw [min_eq_left h] at hp
        linarith only [hp,(min_le_left (δ*x i) D).trans (mul_le_mul_of_nonneg_right hd (hx i))]
      · rw [min_eq_right h] at hp
        linarith only [hp,min_le_right (δ*x i) D]
  have total : min (δ * ∑ i, x i) D ≤ ∑ i, min (δ*x i) D := by
    rw [Finset.mul_sum]
    by_cases h : ∀ i, δ*x i ≤ D
    · simp only [min_eq_left (h _)]
      exact min_le_left _ _
    · push Not at h
      obtain ⟨i,hi⟩ := h
      have u := Finset.single_le_sum (f:=fun j => min (δ*x j) D)
        (fun j _ => le_min (mul_nonneg hd0 (hx j)) hD) (Finset.mem_univ i)
      rw [min_eq_right hi.le] at u
      exact le_trans (min_le_right _ _) u
  have win : (∑ t, if ∃ i, p (Y t i) < x i then w t else 0) ≤
      ∑ i, (q + (x i - min (δ*x i) D)) := by
    refine le_trans ?_ (Finset.sum_le_sum (fun i _ => pay i))
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro t _
    let f := fun i => if p (Y t i) < x i then w t else 0
    have pos (i) (_ : i ∈ Finset.univ) : 0 ≤ f i := by
      unfold f
      split <;> first | exact hw _ | exact le_rfl
    split
    · rename_i h
      obtain ⟨i,hi⟩ := h
      simpa only [f,if_pos hi] using Finset.single_le_sum (f:=f) pos (Finset.mem_univ i)
    · exact Finset.sum_nonneg pos
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Finset.sum_sub_distrib] at win
  have avg : (1-q)/16 * (∑ j ∈ Finset.range 16, p (j+1)) ≤
      85/144 * (1-q)^2 + 2/3*D := by
    have est (j : ℕ) : p j ≤ 10/9*a j + 2/3*D := by
      unfold p
      linarith only [min_le_left (a j/3) D,min_le_right (a j/3) D]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.range 16)
      (fun j _ => est (j+1))) (div_nonneg (sub_nonneg.mpr q1) (by norm_num))) ?_
    norm_num [Finset.sum_range_succ,a]
    nlinarith only [mul_nonneg q0 hD]
  linarith only [win,total,avg,bound,hD]

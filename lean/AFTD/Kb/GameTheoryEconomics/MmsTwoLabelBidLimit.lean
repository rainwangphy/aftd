import AFTD.Prelude

/-!
# mms_two_label_bid_limit

Topic: fair_division   Node: 13fb572075f2

Provenance: helper lemma. IN-3127, OP-4106. The two-label suggestion in state/campaigns/subadditive_half_mms_two_fold.md. This inequality limits the pricing argument of mms_half_winners_improved. It does not limit the optimum allocation.

For each nonnegative discount cap D there exist eight strictly increasing positive price levels above level zero of price zero. Write s(j)=1-j/8, H(j)=(1-s(j)/8)^15 and F(j)=2H(j)-(1-s(j)/4+s(j)^2/120)^15. For every level j from zero through eight, bid x at least that price, discount fraction between zero and one quarter, and nonnegative holding cost, F(j) less the bid plus the discount capped at D less the holding cost plus the sum over levels i=1 to 8 of price i times the increment of H is at most 73/100 times (1+D).
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

theorem mms_two_label_bid_limit (D : ℝ) (hD : 0 ≤ D) :
    let s (j : ℕ) := 1 - (j:ℝ)/8
    let H (j : ℕ) := (1 - s j/8)^15
    let F (j : ℕ) := 2*H j - (1 - s j/4 + (s j)^2/120)^15
    ∃ p : ℕ → ℝ, p 0 = 0 ∧ (∀ j < 8, p j < p (j+1)) ∧
      ∀ j ≤ 8, ∀ x δ t : ℝ, p j ≤ x → 0 ≤ δ → δ ≤ 1/4 → 0 ≤ t →
        F j - (x - min (δ*x) D + t) +
          (∑ i ∈ Finset.range 8, (H (i+1)-H i)*p (i+1)) ≤ 73/100 * (1+D) := by
  intro s H F
  let a j := F j - F 0
  let p j := a j + min (a j/3) D
  have growing (j : ℕ) (hj : j < 8) : a j < a (j+1) := by
    unfold a
    apply sub_lt_sub_right
    interval_cases j <;> norm_num [F,H,s]
  have zero : a 0 = 0 := sub_self _
  have ap (j : ℕ) (hj : j ≤ 8) : 0 ≤ a j := by
    induction j with
    | zero => exact zero.ge
    | succ j ih => exact le_trans (ih (by omega)) (growing j hj).le
  refine ⟨p, by simp [p,zero,min_eq_left hD], ?_, ?_⟩
  · intro j hj
    exact add_lt_add_of_lt_of_le (growing j hj)
      (min_le_min_right D (by linarith only [growing j hj]))
  let q (j : ℕ) := a j + if j < 3 then a j/3 else if j = 3 then min (a j/3) D else D
  have avg : F 0 + (∑ i ∈ Finset.range 8, (H (i+1)-H i)*p (i+1)) ≤ 73/100 * (1+D) := by
    have sub : ∀ j, p j ≤ q j := by
      intro j
      unfold p q
      split
      · exact add_le_add le_rfl (min_le_left _ _)
      · split
        · exact le_rfl
        · exact add_le_add le_rfl (min_le_right _ _)
    refine le_trans (add_le_add le_rfl (Finset.sum_le_sum
      (g:=fun i => (H (i+1)-H i)*q (i+1)) (fun i hi =>
        mul_le_mul_of_nonneg_left (sub _) ?_))) ?_
    · have h := Finset.mem_range.mp hi
      interval_cases i <;> norm_num [H,s]
    · norm_num [Finset.sum_range_succ,q,a,F,H,s]
      rcases le_total (a 3/3) D with h|h <;> norm_num [a,F,H,s] at h
      · rw [min_eq_left h]
        linarith only [h]
      · rw [min_eq_right h]
        linarith only [h]
  intro j hj x δ t px _ hd ht
  have hx : 0 ≤ x :=
    le_trans (add_nonneg (ap j hj) (le_min (by linarith only [ap j hj]) hD)) px
  have pay : a j ≤ x - min (δ*x) D := by
    have hm := (min_le_left (δ*x) D).trans (mul_le_mul_of_nonneg_right hd hx)
    unfold p at px
    rcases le_total (a j/3) D with h|h
    · rw [min_eq_left h] at px
      linarith only [hm,px]
    · rw [min_eq_right h] at px
      linarith only [min_le_right (δ*x) D,px]
  unfold a at pay
  refine le_trans (add_le_add ?_ le_rfl) avg
  rw [sub_le_iff_le_add]
  rw [add_comm (F 0)]
  exact (sub_le_iff_le_add.mp pay).trans (add_le_add (le_add_of_nonneg_right ht) le_rfl)

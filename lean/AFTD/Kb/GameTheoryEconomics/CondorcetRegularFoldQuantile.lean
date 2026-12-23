import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRegularFoldInterval

/-!
# condorcet_regular_fold_quantile

Topic: social_choice   Node: 23252603185c

Provenance: helper lemma. OP-4157, IN-2587. An independent-branch test of the four-seat fold certificate in condorcet_four_local_gap. Election problem from https://hexagonmath.org/pdf/2611.00898v1. The continuous common source test in experiment 74389 motivates the finite reduction.

Let H be a nondecreasing function from natural numbers into the real unit interval and q the fraction of N cutoffs strictly above the argument. The cutoffs more than double. Suppose the fold envelope inequality at u holds at every positive integer, with displacement w and error 1/N, where N and w are positive. At every s at least twice N times w with 4 q(s) u cubed equal to one and u in the unit interval, the squared difference between H(s) and u is at most 4/N.
-/

open Finset
set_option maxHeartbeats 2400000

theorem condorcet_regular_fold_quantile
    {N w : ℕ} (hN : 0 < N) (hw : 0 < w)
    (t : Fin N → ℕ) (sep : ∀ i j, i < j → 2*t i < t j)
    (H : ℕ → ℝ) (mono : Monotone H) (lo : ∀ j, 0 ≤ H j) (hi : ∀ j, H j ≤ 1)
    (s : ℕ) (hs : 2*(N*w) ≤ s)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    let q := fun j => ((Finset.univ.filter (fun i => j < t i)).card:ℝ) / N
    4*q s*u^3 = 1 →
    (∀ j, 0 < j → u-q j*u^4 ≤ H (j+w)-q j*(H j)^4+1/(N:ℝ)) →
    (H s-u)^2 ≤ 4/(N:ℝ) := by
  intro q crit cut
  have nn : (0:ℝ) < N := by exact_mod_cast hN
  have nw := Nat.mul_pos hN hw
  have diff (a b) (ab : a ≤ b) (gap : b ≤ a+a) : 0 ≤ q a - q b ∧ q a - q b ≤ 1/(N:ℝ) := by
    let A := univ.filter fun i => a < t i
    let B := univ.filter fun i => b < t i
    have sub : B ⊆ A := fun i hi => mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt ab (mem_filter.mp hi).2⟩
    have band (i) (hi : i ∈ A \ B) : a < t i ∧ t i ≤ b := by
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
      exact ⟨(mem_filter.mp ha).2, le_of_not_gt fun h => hb (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
    have small : (A \ B).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      have := band i hi
      have := band j hj
      rcases lt_trichotomy i j with h|h|h
      · have := sep i j h
        omega
      · exact h
      · have := sep j i h
        omega
    rw [card_sdiff_of_subset sub] at small
    have sl : (A.card:ℝ) ≤ B.card+1 := by exact_mod_cast (show A.card ≤ B.card+1 by omega)
    have ge : (B.card:ℝ) ≤ A.card := by exact_mod_cast card_le_card sub
    change 0 ≤ (A.card:ℝ)/N-B.card/N ∧ (A.card:ℝ)/N-B.card/N ≤ 1/(N:ℝ)
    rw [←sub_div]
    exact ⟨div_nonneg (sub_nonneg.mpr ge) nn.le,
      div_le_div_of_nonneg_right (by linarith) nn.le⟩
  have pos : 0 ≤ q s := by unfold q; positivity
  have aux (a : ℕ) (ha : s-N*w ≤ a) (hb : a ≤ s) :
      ∃ j, a ≤ j ∧ j < a+N*w ∧ (H j-u)^2 ≤ 4/(N:ℝ) := by
    refine condorcet_regular_fold_interval H q N a (a+N*w) w hN lo hi _ _ pos hu hu' crit le_rfl ?_ ?_ hw
    · intro j hj hk
      rw [abs_le]
      rcases le_total j s with lt|lt
      · obtain ⟨m,n⟩ := diff j s lt (by omega)
        exact ⟨(neg_nonpos.mpr (by positivity)).trans m,n⟩
      · obtain ⟨m,n⟩ := diff s j lt (by omega)
        constructor <;> linarith
    · intro j hj _
      exact cut j (by omega)
  obtain ⟨i,_,ih,li⟩ := aux (s-N*w) le_rfl (by omega)
  obtain ⟨j,sj,_,lj⟩ := aux s (by omega) le_rfl
  have is_le := mono (show i ≤ s by omega)
  have sj' := mono sj
  rcases le_total (H s) u with h|h
  · nlinarith only [li,mul_nonneg (sub_nonneg.mpr is_le) (sub_nonneg.mpr h),sq_nonneg (H s-H i)]
  · nlinarith only [lj,mul_nonneg (sub_nonneg.mpr sj') (sub_nonneg.mpr h),sq_nonneg (H j-H s)]

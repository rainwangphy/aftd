import AFTD.Prelude

/-!
# condorcet_rank_quadrant_deficit

Topic: social_choice   Node: 132a7f003db0

Provenance: helper lemma. OP-4157, IN-2610. The four-seat election question at https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/nested_anchors.md. This is the tail cost estimate for control of the joint ranks of a single child and a response using only the maximum. The corrected LP was 74996.

For weighted input and output scores M,Y, assume M is at most one and has mass at most 1/16 through one half. The output exceeds one half with mass at most one half and the total of Y minus .55 above .8 is at most .074. If the mass with Y at least M reaches one half, the joint region Y above .5 and M above .8, weighted further by 1 minus .6/M, has mass at most .099.
-/

set_option maxHeartbeats 1000000

theorem condorcet_rank_quadrant_deficit
    {Ω : Type} [Fintype Ω] (w M Y : Ω → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hm : ∀ a, M a ≤ 1)
    (low : (∑ a, if M a ≤ 1/2 then w a else 0) ≤ 1/16)
    (high : (∑ a, if 1/2 < Y a then w a else 0) ≤ 1/2)
    (cost : (∑ a, if 4/5 < Y a then w a * (Y a - 11/20) else 0) ≤ 37/500)
    (win : 1/2 ≤ ∑ a, if M a ≤ Y a then w a else 0) :
    (∑ a, if 1/2 < Y a ∧ 4/5 < M a then w a * (1 - (3/5)/M a) else 0) ≤ 99/1000 := by
  classical
  let c (a : Ω) := if 4/5 < Y a then w a * (Y a - 11/20) else 0
  let s (a : Ω) := if M a ≤ Y a then w a else 0
  let l (a : Ω) := if M a ≤ 1/2 then w a else 0
  let h (a : Ω) := if 1/2 < Y a then w a else 0
  let b (a : Ω) := if 1/2 < Y a ∧ 4/5 < M a then w a * (1 - (3/5)/M a) else 0
  have point (a : Ω) : b a ≤ c a + 2/5*(l a + h a - s a) := by
    have wa := hw a
    have cn : 0 ≤ c a := by
      unfold c
      split
      · exact mul_nonneg wa (by linarith)
      exact le_rfl
    have ln : 0 ≤ l a := by unfold l; split <;> linarith
    unfold b
    split
    next e =>
      rcases e with ⟨hy,mb⟩
      have pos : 0 < M a := by linarith
      have g : ((3/5)/M a) * M a = 3/5 := div_mul_cancel₀ _ pos.ne'
      unfold s h
      rw [if_pos hy]
      split
      next y =>
        have slope : 1-(3/5)/M a ≤ M a - 11/20 := by
          apply le_of_mul_le_mul_right _ pos
          linarith only [g,mul_nonneg (show 0 ≤ M a-3/4 by linarith)
            (show 0 ≤ M a-4/5 by linarith)]
        unfold c
        rw [if_pos (mb.trans_le y)]
        linarith only [ln,mul_le_mul_of_nonneg_left (slope.trans (sub_le_sub_right y _)) wa]
      have limit : 1-(3/5)/M a ≤ 2/5 := by
        apply le_of_mul_le_mul_right _ pos
        linarith only [g,hm a]
      linarith only [cn,ln,mul_le_mul_of_nonneg_left limit wa]
    have nonneg : 0 ≤ l a + h a - s a := by
      unfold l h s
      split_ifs <;> linarith
    linarith only [cn,nonneg]
  have total := Finset.sum_le_sum (s:=Finset.univ) fun a _ => point a
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib] at total
  change (∑ a, b a) ≤ _
  change (∑ a, c a) ≤ _ at cost
  change (∑ a, l a) ≤ _ at low
  change (∑ a, h a) ≤ _ at high
  change _ ≤ ∑ a, s a at win
  linarith only [total,low,high,cost,win]

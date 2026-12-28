import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013LateMarkerReduction
import AFTD.Kb.Tcs.Op3013EarlyMarkerCover
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013TwoPassGate
import AFTD.Kb.Tcs.Op3013ThreeTimerExclusion
import AFTD.Kb.Tcs.Op3013ExtraTowerCut
import AFTD.Kb.Tcs.Op3013TimerParameters
import AFTD.Kb.Tcs.Op3013CalibratedResidual
import AFTD.Kb.Tcs.Op3013ExactMissingMarkerCover
import AFTD.Kb.Tcs.Op3013TowerMarkerReduction

/-!
# op_3013_late_marker_cover

Topic: automata   Node: 5a617f4a61e8

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Remaining step after op_3013_late_marker_reduction for the linear upper bound. See the IN-3112 campaign notes.

An absolute linear number of admissible factors suffices to exclude all prepared words in the remaining inexact case of op_3013_missing_marker_cover satisfying Tower.late. The scale is fixed by the excess, a marker is present near the end but absent on the last letter, there is a long initial interval without markers, and the suffix length is at least 2^(m−8 floor(log₂ m)).
-/

set_option maxHeartbeats 1600000

theorem op_3013_late_marker_cover :
    ∃ C : ℕ, ∀ {α : Type} [Finite α] (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ),
      d < n → (∀ q a, q+1 ≤ f q a) →
      GateWidth.Forces f n d (C*n) (fun w =>
        ∀ e r D, GateWidth.Ready f t w n d e r D → GateWidth.Cycle.Prepared f n w →
        0 < D → ∀ hw : n+D < w.length, r < t w[n+D] → t w[n+D] ≤ d →
        4*(d-r) < n-(d+1) → ¬GateWidth.Share.covered t n d w e r →
        GateWidth.Tower.late t w n d e r → False) := by
  refine ⟨1006609, ?_⟩
  intro α _ f t n d hd hf
  classical
  let p := Nat.log 2 (n-(d+1))
  -- Use one common maximum for all the possible marker scales at this p.
  let J := (Nat.log 2 p - 100)/24
  let Q (v : ℕ) (w : List α) :=
    2^(24*J+100) ≤ p → 8*v < J → 128 ≤ v →
    ∀ e r D, GateWidth.Ready f t w n d e r D →
      4*GateWidth.Tower.cap p v ≤ e → e < 16*GateWidth.Tower.cap p v →
      2^(p-J) ≤ d-r →
      ∀ hu : n+e < w.length, ¬GateWidth.Tower.mark t d (GateWidth.Tower.base p v) w[n+e] →
      ∀ hw : n+D < w.length, GateWidth.Tower.mark t d (GateWidth.Tower.base p v) w[n+D] → False
  have step (v : ℕ) (_ : v < p+1) :
      GateWidth.Forces f n d (3072*GateWidth.Packed.fee p v) (Q v) := by
    by_cases good : 2^(24*J+100) ≤ p ∧ 8*v < J ∧ 128 ≤ v
    swap
    · exact GateWidth.Forces.pure (fun _ h a b => False.elim (good ⟨h,a,b⟩))
    obtain ⟨big,vj,vl⟩ := good
    obtain ⟨m,B,K,G,C,A,R,md,mp,mb,da,bp,rk,rn,sp,lo,ke,tail,win,gb,gl,cc,cap⟩ :=
      op_3013_timer_parameters n d p J v hd rfl big vj vl
    let E := 2^(p-2*v+4)
    let b := fun a => decide (GateWidth.Tower.mark t d (GateWidth.Tower.base p v) a)
    have tests := op_3013_three_timer_exclusion f t b n d A B K R E m G C hf md mp mb da bp
      rk rn sp lo ke gb gl cc cap
    have eq : E = 16*GateWidth.Tower.cap p v := by
      unfold E GateWidth.Tower.cap
      rw [pow_add, mul_comm]
      rfl
    refine tests.mono ?_ ?_
    · have cheap : GateWidth.Tower.cap p v ≤ GateWidth.Packed.fee p v :=
        Nat.pow_le_pow_right Nat.zero_lt_two (show p-2*v ≤ p-v/32 by omega)
      omega
    intro w test _ _ _ e r D ready low up sx hu miss hw hit
    exact test e r D ready (win.trans_le low) (by omega) (tail.trans sx)
      hu (by simp [b,miss]) hw (by simp [b,hit])
  have many := GateWidth.Forces.budget (p+1) (fun v => 3072*GateWidth.Packed.fee p v) Q step
  have extra := op_3013_extra_tower_cut f t n d hd hf
  refine (extra.joint many).mono ?_ ?_
  · rw [← Finset.mul_sum]
    have psmall : 2^p ≤ n := by
      by_cases h : n-(d+1) = 0
      · simp [p,h]
        omega
      · exact (Nat.pow_log_le_self 2 h).trans (by omega)
    have := GateWidth.Packed.sum_fee p
    omega
  rintro w ⟨cut,pool⟩ e r D ready prepared pos hw rt td small uncovered late
  let j := p-Nat.log 2 (d-r)
  have large : 2^(24*j+100) ≤ p := cut e r D ready prepared pos hw rt td small uncovered late
  have pn : p ≠ 0 := by
    have := Nat.two_pow_pos (24*j+100)
    omega
  have lg : 24*j+100 ≤ Nat.log 2 p := (Nat.le_log_iff_pow_le Nat.one_lt_two pn).mpr large
  have jb : j ≤ J := by unfold J; omega
  have bound : 2^(24*J+100) ≤ p :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two pn).mp (by unfold J; omega)
  have jm : j ≤ p := Nat.sub_le _ _
  obtain ⟨v,vl,vj,xv,lo,hi,miss,_⟩ := late.2.2
  change 8*v < j at vj
  have xp : 0 < d-r := by omega
  have sx : 2^(p-J) ≤ d-r :=
    (Nat.pow_le_pow_right Nat.zero_lt_two (show p-J ≤ Nat.log 2 (d-r) by unfold j at jb; omega)).trans
      (Nat.pow_log_le_self 2 xp.ne')
  have hu : n+e < w.length := by have := ready.len; omega
  apply pool v (by omega) bound (by omega) vl e r D ready lo hi sx hu (miss hu) hw
  change d-r < GateWidth.Tower.base p v at xv
  exact ⟨by omega,td⟩

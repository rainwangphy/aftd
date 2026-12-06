import AFTD.Prelude
import AFTD.Kb.Physics.DvSpConcurrenceEval
import AFTD.Kb.Physics.SpTreeTerminalBridgeCount
import AFTD.Kb.Physics.DvSpParallelPowerStrict
import AFTD.Kb.Physics.DvSpParallelMonotoneInputs
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.DvSpParallel
import AFTD.Kb.Physics.DvSpLargeSchmidt

/-!
# dv_sp_bridge_zero_power_strict

Topic: quantum_mechanics   Node: 073c05126949

Provenance: helper lemma.

For a bridge-free series-parallel tree, every interior input with unsaturated output, and every real power s>1, the output at the powered input is strictly less than the powered original output.
-/

open Set SeriesParallelTree
namespace DvTreeWork

theorem schmidt_both (a : ℝ) (ha : a ∈ Icc 0 1) :
    (1/2:ℝ) ≤ dv_sp_large_schmidt a ∧ dv_sp_large_schmidt a ≤ 1 := by
  have ha0 : 0 ≤ a := ha.1
  have ha1 : a ≤ 1 := ha.2
  have hrad : 0 ≤ 1-a^2 := by nlinarith
  have hr0 := Real.sqrt_nonneg (1-a^2)
  have hrsq : (Real.sqrt (1-a^2))^2 = 1-a^2 := Real.sq_sqrt hrad
  unfold dv_sp_large_schmidt
  constructor <;> nlinarith

theorem parallel_one_left (b : ℝ) (hb : b ∈ Icc 0 1) : dv_sp_parallel 1 b = 1 := by
  have hb1 := (schmidt_both b hb).2
  have hg : dv_sp_large_schmidt 1 = (1/2:ℝ) := by norm_num [dv_sp_large_schmidt]
  have hp : max (1/2:ℝ) (dv_sp_large_schmidt 1 * dv_sp_large_schmidt b) = 1/2 := by
    apply max_eq_left
    rw [hg]
    nlinarith
  unfold dv_sp_parallel
  rw [hp]
  norm_num

theorem parallel_comm (a b : ℝ) : dv_sp_parallel a b = dv_sp_parallel b a := by
  simp only [dv_sp_parallel, mul_comm (dv_sp_large_schmidt a) (dv_sp_large_schmidt b)]

theorem parallel_one_right (a : ℝ) (ha : a ∈ Icc 0 1) : dv_sp_parallel a 1 = 1 := by
  rw [parallel_comm]
  exact parallel_one_left a ha

theorem parallel_unit (a b : ℝ) (ha : a ∈ Ioc 0 1) (hb : b ∈ Ioc 0 1) :
    dv_sp_parallel a b ∈ Ioc (0:ℝ) 1 := by
  have haI : a ∈ Icc (0:ℝ) 1 := ⟨ha.1.le,ha.2⟩
  have hbI : b ∈ Icc (0:ℝ) 1 := ⟨hb.1.le,hb.2⟩
  by_cases hA : a=1
  · rw [hA, parallel_one_left b hbI]; constructor <;> norm_num
  by_cases hB : b=1
  · rw [hB, parallel_one_right a haI]; constructor <;> norm_num
  have ha' : a ∈ Ioo (0:ℝ) 1 := ⟨ha.1, lt_of_le_of_ne ha.2 hA⟩
  have hb' : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1, lt_of_le_of_ne hb.2 hB⟩
  have hpos := DvSpParallelPowerWork.dvTmp_parallel_pos a b ha' hb'
  have hA := schmidt_both a haI
  have hB := schmidt_both b hbI
  let p := max (1/2:ℝ) (dv_sp_large_schmidt a * dv_sp_large_schmidt b)
  have hp0 : 0 ≤ p := le_trans (by norm_num) (le_max_left ..)
  have hprod : dv_sp_large_schmidt a * dv_sp_large_schmidt b ≤ 1 := by
    have h := mul_nonneg (show 0 ≤ dv_sp_large_schmidt b by linarith [hB.1]) (sub_nonneg.mpr hA.2)
    nlinarith [hB.2]
  have hp1 : p ≤ 1 := max_le (by norm_num) hprod
  have hrad : 0 ≤ p*(1-p) := mul_nonneg hp0 (sub_nonneg.mpr hp1)
  have hsq := Real.sq_sqrt hrad
  have hs0 := Real.sqrt_nonneg (p*(1-p))
  have hmax : 2*Real.sqrt (p*(1-p)) ≤ 1 := by nlinarith [sq_nonneg (p-(1/2:ℝ))]
  exact ⟨hpos, hmax⟩

theorem eval_unit (H : SeriesParallelTree) (c : ℝ) (hc : c ∈ Ioo 0 1) :
    dv_sp_concurrence_eval H c ∈ Ioc (0:ℝ) 1 := by
  induction H with
  | leaf => exact ⟨hc.1,hc.2.le⟩
  | series A B ihA ihB =>
    change dv_sp_concurrence_eval A c * dv_sp_concurrence_eval B c ∈ Ioc (0:ℝ) 1
    constructor
    · exact mul_pos ihA.1 ihB.1
    · have h := mul_nonneg ihB.1.le (sub_nonneg.mpr ihA.2)
      nlinarith [ihB.2]
  | parallel A B ihA ihB =>
    change dv_sp_parallel (dv_sp_concurrence_eval A c) (dv_sp_concurrence_eval B c) ∈ Ioc (0:ℝ) 1
    exact parallel_unit _ _ ihA ihB


theorem power_both (H : SeriesParallelTree) : ∀ (c s : ℝ), c ∈ Ioo (0:ℝ) 1 → 1 < s →
    dv_sp_concurrence_eval H (c^s) ≤ (dv_sp_concurrence_eval H c)^s ∧
    (sp_tree_terminal_bridge_count H = 0 → dv_sp_concurrence_eval H c < 1 →
      dv_sp_concurrence_eval H (c^s) < (dv_sp_concurrence_eval H c)^s) := by
  induction H with
  | leaf =>
    intro c s hc hs
    simp only [dv_sp_concurrence_eval, sp_tree_terminal_bridge_count]
    constructor
    · exact le_rfl
    · intro h; omega
  | series A B ihA ihB =>
    intro c s hc hs
    have hs0 : 0 < s := by linarith
    have hc' : c^s ∈ Ioo (0:ℝ) 1 := ⟨Real.rpow_pos_of_pos hc.1 s, Real.rpow_lt_one hc.1.le hc.2 hs0⟩
    have hA := eval_unit A c hc
    have hB := eval_unit B c hc
    have hA' := eval_unit A (c^s) hc'
    have hB' := eval_unit B (c^s) hc'
    obtain ⟨hwA, htA⟩ := ihA c s hc hs
    obtain ⟨hwB, htB⟩ := ihB c s hc hs
    have hpA : 0 < (dv_sp_concurrence_eval A c)^s := Real.rpow_pos_of_pos hA.1 s
    have hpB : 0 < (dv_sp_concurrence_eval B c)^s := Real.rpow_pos_of_pos hB.1 s
    have hm : (dv_sp_concurrence_eval A c * dv_sp_concurrence_eval B c)^s =
        (dv_sp_concurrence_eval A c)^s * (dv_sp_concurrence_eval B c)^s := Real.mul_rpow hA.1.le hB.1.le
    change dv_sp_concurrence_eval A (c^s) * dv_sp_concurrence_eval B (c^s) ≤
      (dv_sp_concurrence_eval A c * dv_sp_concurrence_eval B c)^s ∧
      (sp_tree_terminal_bridge_count A + sp_tree_terminal_bridge_count B = 0 →
        dv_sp_concurrence_eval A c * dv_sp_concurrence_eval B c < 1 →
        dv_sp_concurrence_eval A (c^s) * dv_sp_concurrence_eval B (c^s) <
          (dv_sp_concurrence_eval A c * dv_sp_concurrence_eval B c)^s)
    rw [hm]
    constructor
    · exact mul_le_mul hwA hwB hB'.1.le hpA.le
    · intro hbridge hu
      have hbridgeA : sp_tree_terminal_bridge_count A = 0 := by omega
      have hbridgeB : sp_tree_terminal_bridge_count B = 0 := by omega
      by_cases hltA : dv_sp_concurrence_eval A c < 1
      · have hstrictA := htA hbridgeA hltA
        exact (mul_lt_mul_of_pos_right hstrictA hB'.1).trans_le (mul_le_mul_of_nonneg_left hwB hpA.le)
      · have heqA : dv_sp_concurrence_eval A c = 1 := by linarith [hA.2]
        have hltB : dv_sp_concurrence_eval B c < 1 := by rw [heqA, one_mul] at hu; exact hu
        have hstrictB := htB hbridgeB hltB
        exact (mul_lt_mul_of_pos_left hstrictB hA'.1).trans_le (mul_le_mul_of_nonneg_right hwA hpB.le)
  | parallel A B ihA ihB =>
    intro c s hc hs
    have hs0 : 0 < s := by linarith
    have hc' : c^s ∈ Ioo (0:ℝ) 1 := ⟨Real.rpow_pos_of_pos hc.1 s, Real.rpow_lt_one hc.1.le hc.2 hs0⟩
    have hA := eval_unit A c hc
    have hB := eval_unit B c hc
    have hA' := eval_unit A (c^s) hc'
    have hB' := eval_unit B (c^s) hc'
    have hroot := eval_unit (.parallel A B) c hc
    have hroot' := eval_unit (.parallel A B) (c^s) hc'
    obtain ⟨hwA, _⟩ := ihA c s hc hs
    obtain ⟨hwB, _⟩ := ihB c s hc hs
    change dv_sp_parallel (dv_sp_concurrence_eval A (c^s)) (dv_sp_concurrence_eval B (c^s)) ≤
      (dv_sp_parallel (dv_sp_concurrence_eval A c) (dv_sp_concurrence_eval B c))^s ∧
      (sp_tree_terminal_bridge_count (.parallel A B) = 0 →
        dv_sp_parallel (dv_sp_concurrence_eval A c) (dv_sp_concurrence_eval B c) < 1 →
        dv_sp_parallel (dv_sp_concurrence_eval A (c^s)) (dv_sp_concurrence_eval B (c^s)) <
          (dv_sp_parallel (dv_sp_concurrence_eval A c) (dv_sp_concurrence_eval B c))^s)
    have hstrict : dv_sp_parallel (dv_sp_concurrence_eval A c) (dv_sp_concurrence_eval B c) < 1 →
        dv_sp_parallel (dv_sp_concurrence_eval A (c^s)) (dv_sp_concurrence_eval B (c^s)) <
          (dv_sp_parallel (dv_sp_concurrence_eval A c) (dv_sp_concurrence_eval B c))^s := by
      intro hu
      have hA1 : dv_sp_concurrence_eval A c < 1 := by
        by_contra h
        have heq : dv_sp_concurrence_eval A c = 1 := by linarith [hA.2]
        rw [heq, parallel_one_left _ ⟨hB.1.le,hB.2⟩] at hu
        linarith
      have hB1 : dv_sp_concurrence_eval B c < 1 := by
        by_contra h
        have heq : dv_sp_concurrence_eval B c = 1 := by linarith [hB.2]
        rw [heq, parallel_one_right _ ⟨hA.1.le,hA.2⟩] at hu
        linarith
      have hpA : (dv_sp_concurrence_eval A c)^s ∈ Icc (0:ℝ) 1 :=
        ⟨(Real.rpow_pos_of_pos hA.1 s).le, Real.rpow_le_one hA.1.le hA.2 hs0.le⟩
      have hpB : (dv_sp_concurrence_eval B c)^s ∈ Icc (0:ℝ) 1 :=
        ⟨(Real.rpow_pos_of_pos hB.1 s).le, Real.rpow_le_one hB.1.le hB.2 hs0.le⟩
      have hmono := dv_sp_parallel_monotone_inputs _ _ _ _ ⟨hA'.1.le,hA'.2⟩ ⟨hB'.1.le,hB'.2⟩ hpA hpB hwA hwB
      have hpower := dv_sp_parallel_power_strict (dv_sp_concurrence_eval A c) (dv_sp_concurrence_eval B c) s
        ⟨hA.1,hA1⟩ ⟨hB.1,hB1⟩ hs hu
      exact hmono.trans_lt hpower
    constructor
    · by_cases hu : dv_sp_parallel (dv_sp_concurrence_eval A c) (dv_sp_concurrence_eval B c) < 1
      · exact (hstrict hu).le
      · have heq : dv_sp_parallel (dv_sp_concurrence_eval A c) (dv_sp_concurrence_eval B c) = 1 := by
          change 0 < dv_sp_parallel (dv_sp_concurrence_eval A c) (dv_sp_concurrence_eval B c) ∧
            dv_sp_parallel (dv_sp_concurrence_eval A c) (dv_sp_concurrence_eval B c) ≤ 1 at hroot
          linarith [hroot.2]
        rw [heq, Real.one_rpow]
        exact hroot'.2
    · intro _ hu
      exact hstrict hu

end DvTreeWork

theorem dv_sp_bridge_zero_power_strict (H : SeriesParallelTree) (hbridge : sp_tree_terminal_bridge_count H = 0) (c s : ℝ) (hc : c ∈ Set.Ioo 0 1) (hs : 1 < s) (hu : dv_sp_concurrence_eval H c < 1) : dv_sp_concurrence_eval H (c ^ s) < (dv_sp_concurrence_eval H c) ^ s := by
  exact (DvTreeWork.power_both H c s hc hs).2 hbridge hu

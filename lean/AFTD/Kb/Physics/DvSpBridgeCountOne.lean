import AFTD.Prelude
import AFTD.Kb.Physics.DvSpConcurrenceEval
import AFTD.Kb.Physics.DvSpBridgeCountZeroSaturates
import AFTD.Kb.Physics.SpTreeTerminalBridgeCount
import AFTD.Kb.Physics.DvSpBridgeZeroFixedPointUnique
import AFTD.Kb.Physics.DvSpParallelMonotoneInputs
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.DvSpLargeSchmidt
import AFTD.Kb.Physics.DvSpBridgeZeroPowerStrict
import AFTD.Kb.Physics.DvSpParallel

/-!
# dv_sp_bridge_count_one

Topic: quantum_mechanics   Node: 54478d0a427b

Provenance: helper lemma. step towards dv_sp_hierarchical_phase_classification

If a tree has exactly one terminal bridge, there is s in [0,1) with dv_sp_concurrence_eval H c = c on [s,1] and dv_sp_concurrence_eval H c < c on (0,s).
-/

open Set SeriesParallelTree
namespace DvBridgeOneCodex

def Phase (F : ℝ → ℝ) (s : ℝ) : Prop :=
  0 ≤ s ∧ s < 1 ∧ (∀ c ∈ Icc s 1, F c = c) ∧
    (∀ c ∈ Ioo (0:ℝ) s, F c < c)

def Sat (F : ℝ → ℝ) (s : ℝ) : Prop :=
  0 ≤ s ∧ s < 1 ∧ (∀ c ∈ Icc s 1, F c = 1) ∧
   (∀ c ∈ Ioo (0:ℝ) s, F c < 1)

theorem combine (F G : ℝ → ℝ) (a b : ℝ) (ha : Phase F a) (hb : Sat G b)
    (hf : ∀ c ∈ Ioo (0:ℝ) 1, F c ∈ Ioc (0:ℝ) 1)
    (hg : ∀ c ∈ Ioo (0:ℝ) 1, G c ∈ Ioc (0:ℝ) 1) :
    Phase (fun c => F c * G c) (max a b) := by
  rcases ha with ⟨ha0,ha1,haf,has⟩
  rcases hb with ⟨hb0,hb1,hbf,hbs⟩
  refine ⟨le_trans ha0 (le_max_left ..), max_lt ha1 hb1, ?_, ?_⟩
  · intro c hc
    change F c * G c = c
    rw [haf c ⟨le_trans (le_max_left ..) hc.1,hc.2⟩, hbf c ⟨le_trans (le_max_right ..) hc.1,hc.2⟩]
    ring
  · intro c hc
    have hc1 : c < 1 := lt_trans hc.2 (max_lt ha1 hb1)
    have hfc := hf c ⟨hc.1,hc1⟩
    have hgc := hg c ⟨hc.1,hc1⟩
    have hfle : F c ≤ c := by
      by_cases hca : c < a
      · exact (has c ⟨hc.1,hca⟩).le
      · rw [haf c ⟨le_of_not_gt hca,hc1.le⟩]
    have hor : c < a ∨ c < b := lt_max_iff.mp hc.2
    rcases hor with hca | hcb
    · have hflt := has c ⟨hc.1,hca⟩
      nlinarith [mul_nonneg hfc.1.le (sub_nonneg.mpr hgc.2)]
    · have hglt := hbs c ⟨hc.1,hcb⟩
      nlinarith [mul_pos hfc.1 (sub_pos.mpr hglt)]

theorem eval_zero (H : SeriesParallelTree) : dv_sp_concurrence_eval H 0 = 0 := by
  induction H with
  | leaf => rfl
  | series A B ihA ihB => simp [dv_sp_concurrence_eval,ihA,ihB]
  | parallel A B ihA ihB =>
    norm_num [dv_sp_concurrence_eval,ihA,ihB,dv_sp_parallel,dv_sp_large_schmidt]

theorem eval_closed (H : SeriesParallelTree) (c : ℝ) (hc : c ∈ Icc (0:ℝ) 1) :
    dv_sp_concurrence_eval H c ∈ Icc (0:ℝ) 1 := by
  by_cases h0 : c = 0
  · subst c; simp [eval_zero]
  by_cases h1 : c = 1
  · subst c; simp [DvSaturateWork.eval_one]
  have hx : c ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hc.1 (Ne.symm h0), lt_of_le_of_ne hc.2 h1⟩
  exact ⟨(DvTreeWork.eval_unit H c hx).1.le,(DvTreeWork.eval_unit H c hx).2⟩

theorem eval_mono (H : SeriesParallelTree) : MonotoneOn (dv_sp_concurrence_eval H) (Icc (0:ℝ) 1) := by
  induction H with
  | leaf => intro x hx y hy hxy; exact hxy
  | series A B ihA ihB =>
    intro x hx y hy hxy
    change dv_sp_concurrence_eval A x * dv_sp_concurrence_eval B x ≤ dv_sp_concurrence_eval A y * dv_sp_concurrence_eval B y
    exact mul_le_mul (ihA hx hy hxy) (ihB hx hy hxy) (eval_closed B x hx).1 (eval_closed A y hy).1
  | parallel A B ihA ihB =>
    intro x hx y hy hxy
    change dv_sp_parallel (dv_sp_concurrence_eval A x) (dv_sp_concurrence_eval B x) ≤ dv_sp_parallel (dv_sp_concurrence_eval A y) (dv_sp_concurrence_eval B y)
    exact dv_sp_parallel_monotone_inputs _ _ _ _ (eval_closed A x hx) (eval_closed B x hx)
      (eval_closed A y hy) (eval_closed B y hy) (ihA hx hy hxy) (ihB hx hy hxy)

theorem sat_strict (H : SeriesParallelTree) (hb : sp_tree_terminal_bridge_count H = 0) :
    ∃ s, Sat (dv_sp_concurrence_eval H) s := by
  obtain ⟨u,hu0,hu1,hu⟩ := dv_sp_bridge_count_zero_saturates H hb
  let S : Set ℝ := Icc (0:ℝ) 1 ∩ (dv_sp_concurrence_eval H) ⁻¹' {1}
  have hclosed : IsClosed S := isClosed_Icc.inter (isClosed_singleton.preimage (DvSaturateWork.eval_continuous H))
  have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed (by intro x hx; exact hx.1)
  have huS : u ∈ S := ⟨⟨hu0,hu1.le⟩, hu u ⟨le_rfl,hu1.le⟩⟩
  obtain ⟨s,hsS,hsleast⟩ := hcompact.exists_isLeast ⟨u,huS⟩
  have hs0 : 0 ≤ s := hsS.1.1
  have hs1 : s < 1 := lt_of_le_of_lt (hsleast huS) hu1
  have hse : dv_sp_concurrence_eval H s = 1 := hsS.2
  refine ⟨s, hs0, hs1, ?_, ?_⟩
  · intro c hc
    have hc0 : 0 ≤ c := le_trans hs0 hc.1
    have hm := eval_mono H ⟨hs0,hs1.le⟩ ⟨hc0,hc.2⟩ hc.1
    have hr := eval_closed H c ⟨hc0,hc.2⟩
    rw [hse] at hm
    linarith [hr.2]
  · intro c hc
    have hc1 : c ≤ 1 := (lt_trans hc.2 hs1).le
    have hr := eval_closed H c ⟨hc.1.le,hc1⟩
    by_contra hn
    have he : dv_sp_concurrence_eval H c = 1 := by linarith [hr.2]
    have hcS : c ∈ S := ⟨⟨hc.1.le,hc1⟩,he⟩
    have := hsleast hcS
    linarith [hc.2]

theorem one_aux
    (sat : ∀ H : SeriesParallelTree, sp_tree_terminal_bridge_count H = 0 →
      ∃ s, Sat (dv_sp_concurrence_eval H) s) :
    ∀ H : SeriesParallelTree, sp_tree_terminal_bridge_count H = 1 →
      ∃ s, Phase (dv_sp_concurrence_eval H) s := by
  intro H
  induction H with
  | leaf =>
    intro h
    refine ⟨0, by norm_num [Phase, dv_sp_concurrence_eval]⟩
  | parallel A B ihA ihB =>
    intro h
    simp [sp_tree_terminal_bridge_count] at h
  | series A B ihA ihB =>
    intro h
    have hsum : sp_tree_terminal_bridge_count A + sp_tree_terminal_bridge_count B = 1 := h
    have hc : (sp_tree_terminal_bridge_count A = 1 ∧ sp_tree_terminal_bridge_count B = 0) ∨
        (sp_tree_terminal_bridge_count A = 0 ∧ sp_tree_terminal_bridge_count B = 1) := by omega
    rcases hc with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · obtain ⟨a,ha⟩ := ihA ha
      obtain ⟨b,hb⟩ := sat B hb
      refine ⟨max a b, ?_⟩
      exact combine _ _ a b ha hb (DvTreeWork.eval_unit A) (DvTreeWork.eval_unit B)
    · obtain ⟨a,hphase⟩ := ihB hb
      obtain ⟨b,hsat⟩ := sat A ha
      refine ⟨max a b, ?_⟩
      have h := combine _ _ a b hphase hsat (DvTreeWork.eval_unit B) (DvTreeWork.eval_unit A)
      simpa only [dv_sp_concurrence_eval, mul_comm] using h

end DvBridgeOneCodex

/-- Exactly one terminal bridge produces a fixed interval [s,1] with dv_sp_concurrence_eval H below the identity on (0,s). -/
theorem dv_sp_bridge_count_one (H : SeriesParallelTree) (h : sp_tree_terminal_bridge_count H = 1) :
    ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ (∀ c ∈ Set.Icc s 1, dv_sp_concurrence_eval H c = c) ∧
      (∀ c ∈ Set.Ioo 0 s, dv_sp_concurrence_eval H c < c) := by
  exact DvBridgeOneCodex.one_aux DvBridgeOneCodex.sat_strict H h

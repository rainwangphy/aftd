import AFTD.Prelude
import AFTD.Kb.Tcs.MultislopeLevelFlow
import AFTD.Kb.Tcs.MultislopeFlowCapacity
import AFTD.Kb.Tcs.MultislopeExitDuration

/-!
# multislope_flow_closed

Topic: online_algorithms   Node: 2602f230e16e

Provenance: helper lemma. Helper for randomized_multislope_ski_level_flow_iff (OP-3626), arXiv:2612.13287 §7. The level game with measure-valued flows is in https://research.luminaryoddities.org/LO-2026-0497/v/1. The finite logarithmic test builds on AFTD’s OP-3377 technique note.

For m≥1 and levels strictly increasing from zero through m, suppose R>1 and the level flow conditions hold for each positive initial credit δ in place of zero. Then multislope_level_flow m d R holds.
-/

namespace SkiSlack
open Finset Filter
open scoped Topology

lemma suffix {m i j : ℕ} {f : ℕ → ℕ → ℝ} {R : ℝ} (hR : 1 < R)
    (hf : ∀ k ∈ Ioc i m, 0 ≤ f i k) (hcap : ∑ k ∈ Ioc i m, f i k ≤ 1)
    (hj : j ∈ Ioc i m) :
    0 < R - ∑ k ∈ Icc j m, f i k ∧
      R - ∑ k ∈ Icc j m, f i k ≤ R - ∑ k ∈ Ioc j m, f i k := by
  have hsub : Icc j m ⊆ Ioc i m := fun k hk => mem_Ioc.mpr
    ⟨(mem_Ioc.mp hj).1.trans_le (mem_Icc.mp hk).1, (mem_Icc.mp hk).2⟩
  exact ⟨sub_pos.mpr (lt_of_le_of_lt
    ((sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hf k hk)).trans hcap) hR),
    sub_le_sub_left (sum_le_sum_of_subset_of_nonneg Ioc_subset_Icc_self
      (fun k hk _ => hf k (hsub hk))) _⟩

lemma duration {m i : ℕ} {f : ℕ → ℕ → ℝ} {R : ℝ} (hR : 1 < R)
    (hf : ∀ k ∈ Ioc i m, 0 ≤ f i k) (hcap : ∑ k ∈ Ioc i m, f i k ≤ 1)
    (d : ℕ → ℝ) (u : ℕ → ℕ → ℕ → ℝ)
    (hu : ∀ k ∈ Ioc i m, Tendsto (fun n => u n i k) atTop (𝓝 (f i k))) :
    Tendsto (fun n => multislope_exit_duration m i d R (u n)) atTop
      (𝓝 (multislope_exit_duration m i d R f)) := by
  unfold multislope_exit_duration
  refine tendsto_finsetSum _ fun j hj => ?_
  obtain ⟨hp,hle⟩ := suffix hR hf hcap hj
  have hsub : Icc j m ⊆ Ioc i m := fun k hk => mem_Ioc.mpr
    ⟨(mem_Ioc.mp hj).1.trans_le (mem_Icc.mp hk).1, (mem_Icc.mp hk).2⟩
  refine tendsto_const_nhds.mul (Tendsto.log (Tendsto.div ?_ ?_ hp.ne')
    (div_pos (hp.trans_le hle) hp).ne')
  · exact tendsto_const_nhds.sub (tendsto_finsetSum (Ioc j m)
      (fun k hk => hu k (hsub (Ioc_subset_Icc_self hk))))
  · exact tendsto_const_nhds.sub (tendsto_finsetSum (Icc j m)
      (fun k hk => hu k (hsub hk)))

lemma select {m : ℕ} {B : ℝ} (hB : 0 ≤ B) (f g : ℕ → ℕ → ℕ → ℝ) (c : ℕ → ℕ → ℝ)
    (hb : ∀ n i j, i < j → j ≤ m → 0 ≤ f n i j ∧ 0 ≤ g n i j ∧ f n i j + g n i j ≤ 1)
    (hc : ∀ n i, i ≤ m → 0 ≤ c n i ∧ c n i ≤ B) :
    ∃ (F G : ℕ → ℕ → ℝ) (C : ℕ → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ i j, i < j → j ≤ m → Tendsto (fun n => f (φ n) i j) atTop (𝓝 (F i j))) ∧
      (∀ i j, i < j → j ≤ m → Tendsto (fun n => g (φ n) i j) atTop (𝓝 (G i j))) ∧
      (∀ i, i ≤ m → Tendsto (fun n => c (φ n) i) atTop (𝓝 (C i))) := by
  let clip (p : ℕ → ℕ → ℝ) := fun i j => if i < j ∧ j ≤ m then p i j else 0
  let z (n : ℕ) := (clip (f n), clip (g n), fun i => if i ≤ m then c n i else 0)
  have hz (n : ℕ) : z n ∈ Set.Icc 0 (1, 1, fun _ => B) := by
    constructor
    · refine ⟨fun i j => ?_, fun i j => ?_, fun i => ?_⟩
      · change 0 ≤ if i < j ∧ j ≤ m then f n i j else 0
        split
        · rename_i h; exact (hb n i j h.1 h.2).1
        · exact le_rfl
      · change 0 ≤ if i < j ∧ j ≤ m then g n i j else 0
        split
        · rename_i h; exact (hb n i j h.1 h.2).2.1
        · exact le_rfl
      · change 0 ≤ if i ≤ m then c n i else 0
        split
        · rename_i h; exact (hc n i h).1
        · exact le_rfl
    · refine ⟨fun i j => ?_, fun i j => ?_, fun i => ?_⟩
      · change (if i < j ∧ j ≤ m then f n i j else 0) ≤ 1
        split
        · rename_i h; linarith only [hb n i j h.1 h.2]
        · exact zero_le_one
      · change (if i < j ∧ j ≤ m then g n i j else 0) ≤ 1
        split
        · rename_i h; linarith only [hb n i j h.1 h.2]
        · exact zero_le_one
      · change (if i ≤ m then c n i else 0) ≤ B
        split
        · rename_i h; exact (hc n i h).2
        · exact hB
  obtain ⟨⟨F,G,C⟩,_,φ,hφ,t⟩ := isCompact_Icc.tendsto_subseq hz
  refine ⟨F,G,C,φ,hφ,?_,?_,?_⟩
  · intro i j hij hjm
    simpa only [Function.comp_def, z, clip, if_pos (And.intro hij hjm)] using
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp t.fst_nhds i) j
  · intro i j hij hjm
    simpa only [Function.comp_def, z, clip, if_pos (And.intro hij hjm)] using
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp t.snd_nhds.fst_nhds i) j
  · intro i him
    simpa only [Function.comp_def, z, if_pos him] using tendsto_pi_nhds.mp t.snd_nhds.snd_nhds i

end SkiSlack

open Finset Filter SkiSlack
open scoped Topology

set_option maxHeartbeats 1000000

theorem multislope_flow_closed (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : d 0 = 0)
    (hi : ∀ i j, i < j → j ≤ m → d i < d j) (R : ℝ) (hR : 1 < R)
    (h : ∀ δ : ℝ, 0 < δ → ∃ (f g : ℕ → ℕ → ℝ) (C : ℕ → ℝ),
      C 0 = δ ∧ (∀ i, i ≤ m → 0 ≤ C i) ∧
      (∀ i j, i < j → j ≤ m → 0 ≤ f i j ∧ 0 ≤ g i j) ∧
      ∀ i, i < m →
        (∑ j ∈ Finset.Ioc i m, (f i j + g i j)) =
          (if i = 0 then 1 else ∑ k ∈ Finset.range i, (f k i + g k i)) ∧
        (∑ j ∈ Finset.Ioc i m, d j * g i j) ≤ C i ∧
        multislope_exit_duration m i d R f ≤ d (i+1) - d i ∧
        C (i+1) ≤ C i - (∑ j ∈ Finset.Ioc i m, d j * g i j) +
          R * (d (i+1) - d i - multislope_exit_duration m i d R f)) :
    multislope_level_flow m d R := by
  choose f g c hzero hc hfg hrows using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  have hr : 0 ≤ R := by linarith
  have hdj (j : ℕ) (hj : 0 < j) (hjm : j ≤ m) : 0 ≤ d j := hd ▸ (hi 0 j hj hjm).le
  have hnn (n i j : ℕ) (hj : j ∈ Ioc i m) : 0 ≤ f n i j ∧ 0 ≤ g n i j :=
    hfg n i j (mem_Ioc.mp hj).1 (mem_Ioc.mp hj).2
  have hcap (n i : ℕ) (him : i < m) : ∑ j ∈ Ioc i m, (f n i j + g n i j) ≤ 1 :=
    multislope_flow_capacity (fun a b => f n a b + g n a b)
      (fun a b hab hbm => add_nonneg (hfg n a b hab hbm).1 (hfg n a b hab hbm).2)
      (fun a ham => (hrows n a ham).1) i him
  have hfc (n i : ℕ) (him : i < m) : ∑ j ∈ Ioc i m, f n i j ≤ 1 :=
    le_trans (sum_le_sum fun j hj => le_add_of_nonneg_right (hnn n i j hj).2) (hcap n i him)
  have hb (n i j : ℕ) (hij : i < j) (hjm : j ≤ m) :
      0 ≤ f n i j ∧ 0 ≤ g n i j ∧ f n i j + g n i j ≤ 1 := by
    obtain ⟨ha,hb⟩ := hfg n i j hij hjm
    exact ⟨ha,hb,(single_le_sum (f := fun k => f n i k + g n i k)
      (fun k hk => add_nonneg (hnn n i k hk).1 (hnn n i k hk).2)
      (mem_Ioc.mpr ⟨hij,hjm⟩)).trans (hcap n i (hij.trans_le hjm))⟩
  have hc' (n i : ℕ) (him : i ≤ m) : c n i ≤ 1 + R * d i := by
    induction i with
    | zero =>
      rw [hzero, hd, mul_zero, add_zero]
      exact (div_le_iff₀ (by positivity)).mpr (by simp)
    | succ i ih =>
      have hp : 0 ≤ ∑ j ∈ Ioc i m, d j * g n i j :=
        sum_nonneg fun j hj => mul_nonneg
          (hdj j (Nat.zero_lt_of_lt (mem_Ioc.mp hj).1) (mem_Ioc.mp hj).2) (hnn n i j hj).2
      have hH : 0 ≤ multislope_exit_duration m i d R (f n) := by
        unfold multislope_exit_duration
        refine sum_nonneg fun j hj => mul_nonneg
          (hdj j (Nat.zero_lt_of_lt (mem_Ioc.mp hj).1) (mem_Ioc.mp hj).2) (Real.log_nonneg ?_)
        obtain ⟨hp',hr'⟩ := suffix hR (fun k hk => (hnn n i k hk).1) (hfc n i him) hj
        exact (one_le_div hp').mpr hr'
      linarith only [(hrows n i him).2.2.2, ih (by omega), hp, mul_nonneg hr hH]
  have hcb (n i : ℕ) (him : i ≤ m) : 0 ≤ c n i ∧ c n i ≤ 1 + R * d m := by
    have hdi : d i ≤ d m := (lt_or_eq_of_le him).elim (fun h => (hi i m h le_rfl).le)
      (fun h => (congrArg d h).le)
    exact ⟨hc n i him, (hc' n i him).trans (by gcongr)⟩
  obtain ⟨F,G,C,φ,mono,tf,tg,tc⟩ := SkiSlack.select
    (add_nonneg zero_le_one (mul_nonneg hr (hdj m hm le_rfl))) f g c hb hcb
  have hn (i j : ℕ) (hij : i < j) (hjm : j ≤ m) : 0 ≤ F i j ∧ 0 ≤ G i j :=
    ⟨ge_of_tendsto' (tf i j hij hjm) (fun n => (hfg (φ n) i j hij hjm).1),
     ge_of_tendsto' (tg i j hij hjm) (fun n => (hfg (φ n) i j hij hjm).2)⟩
  refine ⟨F,G,C,?_,fun i him => ge_of_tendsto' (tc i him) (fun n => hc (φ n) i him), hn, ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (tc 0 (Nat.zero_le _))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp mono.tendsto_atTop)
      (Eventually.of_forall fun n => hzero (φ n))
  intro i him
  have ft (j : ℕ) (hj : j ∈ Ioc i m) := tf i j (mem_Ioc.mp hj).1 (mem_Ioc.mp hj).2
  have gt (j : ℕ) (hj : j ∈ Ioc i m) := tg i j (mem_Ioc.mp hj).1 (mem_Ioc.mp hj).2
  have hF : ∑ j ∈ Ioc i m, F i j ≤ 1 :=
    le_of_tendsto' (tendsto_finsetSum _ ft) fun n => hfc (φ n) i him
  have ht := duration hR (fun j hj => (hn i j (mem_Ioc.mp hj).1 (mem_Ioc.mp hj).2).1)
    hF d (fun n => f (φ n)) ft
  have pt := tendsto_finsetSum (Ioc i m) fun j hj => (gt j hj).const_mul (d j)
  refine ⟨?_,le_of_tendsto_of_tendsto' pt (tc i him.le) (fun n => (hrows (φ n) i him).2.1),
    le_of_tendsto' ht (fun n => (hrows (φ n) i him).2.2.1), ?_⟩
  · have tout := tendsto_finsetSum (Ioc i m) fun j hj => (ft j hj).add (gt j hj)
    by_cases hi0 : i = 0
    · rw [if_pos hi0]
      exact tendsto_nhds_unique_of_eventuallyEq tout tendsto_const_nhds
        (Eventually.of_forall fun n => by simpa only [if_pos hi0] using (hrows (φ n) i him).1)
    · rw [if_neg hi0]
      have tin := tendsto_finsetSum (range i) fun k hk =>
        (tf k i (mem_range.mp hk) him.le).add (tg k i (mem_range.mp hk) him.le)
      exact tendsto_nhds_unique_of_eventuallyEq tout tin
        (Eventually.of_forall fun n => by simpa only [if_neg hi0] using (hrows (φ n) i him).1)
  · exact le_of_tendsto_of_tendsto' (tc (i+1) him)
      (((tc i him.le).sub pt).add ((tendsto_const_nhds.sub ht).const_mul R))
      (fun n => (hrows (φ n) i him).2.2.2)

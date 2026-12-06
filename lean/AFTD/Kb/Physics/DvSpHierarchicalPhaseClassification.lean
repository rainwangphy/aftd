import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.DvSpConcurrenceEval
import AFTD.Kb.Physics.SpTreeTerminalBridgeCount
import AFTD.Kb.Physics.SpTreeMinPathLen
import AFTD.Kb.Physics.DvSpBridgeCountLtId
import AFTD.Kb.Physics.DvSpBridgeCountZeroSaturates
import AFTD.Kb.Physics.DvSpBridgeZeroMinPathOne
import AFTD.Kb.Physics.DvSpBridgeCountOne
import AFTD.Kb.Physics.DvSpBridgeZeroMinPathTwo

/-!
# dv_sp_hierarchical_phase_classification

Topic: quantum_mechanics   Node: cd286719ef42

Provenance: original. Related work: He, Hou, Shu and Zhao, arXiv:2612.01750v1, Theorem 4.21 and Corollary 4.28; Hu et al., Science Advances 11, eadt2404 (2025), supplement §S2.

For each finite binary series-parallel tree H let F be dv_sp_concurrence_eval H, b its count of terminal bridges, and d its shortest terminal path length. If b=0 and d≥2, some r in (0,1) satisfies F(r)=r, every 0<c<r has F(c)<c and iterates tending to zero, and every r<c<1 has c<F(c) and reaches 1 after finitely many iterations. If b=0 and d=1 every interior c has c<F(c) and reaches 1 after finitely many iterations. If b=1, some s in [0,1) has every point of [s,1] fixed, while every 0<c<s has F(c)<c and iterates tending to zero. If b≥2 every interior c has F(c)<c and iterates tending to zero.
-/

open Set Filter Function
namespace DvOrbitCodex

theorem limit_fixed (F : ℝ → ℝ) (u c L : ℝ)
    (hcont : ContinuousOn F (Icc 0 u))
    (hmem : ∀ n : ℕ, (F^[n]) c ∈ Icc (0:ℝ) u)
    (hL : L ∈ Icc (0:ℝ) u)
    (ht : Tendsto (fun n : ℕ => (F^[n]) c) atTop (nhds L)) : F L = L := by
  have hwithin : Tendsto (fun n : ℕ => (F^[n]) c) atTop (nhdsWithin L (Icc 0 u)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Filter.Eventually.of_forall hmem⟩
  have hfc : Tendsto F (nhdsWithin L (Icc 0 u)) (nhds (F L)) := hcont L hL
  have hF : Tendsto (fun n : ℕ => F ((F^[n]) c)) atTop (nhds (F L)) := hfc.comp hwithin
  have hn : Tendsto (fun n : ℕ => (F^[n+1]) c) atTop (nhds L) := ht.comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique hF
  simpa only [Function.iterate_succ_apply'] using hn

theorem zero (F : ℝ → ℝ) (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1)
    (hmap : MapsTo F (Icc 0 u) (Icc 0 u)) (h0 : F 0 = 0)
    (hcont : ContinuousOn F (Icc 0 u)) (hlt : ∀ x ∈ Ioo (0:ℝ) u, F x < x)
    (c : ℝ) (hc : c ∈ Ioo (0:ℝ) u) :
    Tendsto (fun n : ℕ => (F^[n]) c) atTop (nhds 0) := by
  let q : ℕ → ℝ := fun n => (F^[n]) c
  have hprop : ∀ n, q n ∈ Icc (0:ℝ) u ∧ q n ≤ c := by
    intro n
    induction n with
    | zero => exact ⟨⟨hc.1.le,hc.2.le⟩,le_rfl⟩
    | succ n ih =>
      have hstep : F (q n) ≤ q n := by
        by_cases hz : q n = 0
        · rw [hz,h0]
        · have hx : q n ∈ Ioo (0:ℝ) u := ⟨lt_of_le_of_ne ih.1.1 (Ne.symm hz), lt_of_le_of_lt ih.2 hc.2⟩
          exact (hlt (q n) hx).le
      have hn : q (n+1) = F (q n) := by simp only [q, Function.iterate_succ_apply']
      rw [hn]
      exact ⟨hmap ih.1,le_trans hstep ih.2⟩
  have hstep : ∀ n, q (n+1) ≤ q n := by
    intro n
    have hn : q (n+1) = F (q n) := by simp only [q, Function.iterate_succ_apply']
    rw [hn]
    by_cases hz : q n = 0
    · rw [hz,h0]
    · have hx : q n ∈ Ioo (0:ℝ) u := ⟨lt_of_le_of_ne (hprop n).1.1 (Ne.symm hz), lt_of_le_of_lt (hprop n).2 hc.2⟩
      exact (hlt (q n) hx).le
  have hanti : Antitone q := antitone_nat_of_succ_le hstep
  have hbdd : BddBelow (Set.range q) := ⟨0, by rintro - ⟨n,rfl⟩; exact (hprop n).1.1⟩
  have ht := tendsto_atTop_ciInf hanti hbdd
  let L : ℝ := ⨅ n, q n
  have hL0 : 0 ≤ L := le_ciInf (fun n => (hprop n).1.1)
  have hLc : L ≤ c := by simpa [q] using (ciInf_le hbdd 0)
  have hLu : L < u := lt_of_le_of_lt hLc hc.2
  have hfix := limit_fixed F u c L hcont (fun n => (hprop n).1) ⟨hL0,hLu.le⟩ ht
  have hLeq : L = 0 := by
    by_contra hn
    have hLp : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hn)
    have hstrict := hlt L ⟨hLp,hLu⟩
    linarith
  change Tendsto q atTop (nhds L) at ht
  rw [hLeq] at ht
  exact ht

theorem one (F : ℝ → ℝ) (w : ℝ) (hw : 0 ≤ w) (hw1 : w < 1)
    (hmap : MapsTo F (Icc 0 1) (Icc 0 1)) (hcont : ContinuousOn F (Icc 0 1))
    (h1 : F 1 = 1) (hgt : ∀ x ∈ Ioo w 1, x < F x)
    (c : ℝ) (hc : c ∈ Ioo w 1) :
    Tendsto (fun n : ℕ => (F^[n]) c) atTop (nhds 1) := by
  let q : ℕ → ℝ := fun n => (F^[n]) c
  have hc0 : 0 ≤ c := le_trans hw hc.1.le
  have hprop : ∀ n, q n ∈ Icc (0:ℝ) 1 ∧ c ≤ q n := by
    intro n
    induction n with
    | zero => exact ⟨⟨hc0,hc.2.le⟩,le_rfl⟩
    | succ n ih =>
      have hstep : q n ≤ F (q n) := by
        by_cases hz : q n = 1
        · rw [hz,h1]
        · have hx : q n ∈ Ioo w 1 := ⟨lt_of_lt_of_le hc.1 ih.2, lt_of_le_of_ne ih.1.2 hz⟩
          exact (hgt (q n) hx).le
      have hn : q (n+1) = F (q n) := by simp only [q, Function.iterate_succ_apply']
      rw [hn]
      exact ⟨hmap ih.1,le_trans ih.2 hstep⟩
  have hstep : ∀ n, q n ≤ q (n+1) := by
    intro n
    have hn : q (n+1) = F (q n) := by simp only [q, Function.iterate_succ_apply']
    rw [hn]
    by_cases hz : q n = 1
    · rw [hz,h1]
    · have hx : q n ∈ Ioo w 1 := ⟨lt_of_lt_of_le hc.1 (hprop n).2, lt_of_le_of_ne (hprop n).1.2 hz⟩
      exact (hgt (q n) hx).le
  have hmono : Monotone q := monotone_nat_of_le_succ hstep
  have hbdd : BddAbove (Set.range q) := ⟨1, by rintro - ⟨n,rfl⟩; exact (hprop n).1.2⟩
  have ht := tendsto_atTop_ciSup hmono hbdd
  let L : ℝ := ⨆ n, q n
  have hL1 : L ≤ 1 := ciSup_le (fun n => (hprop n).1.2)
  have hcL : c ≤ L := by simpa [q] using (le_ciSup hbdd 0)
  have hwL : w < L := lt_of_lt_of_le hc.1 hcL
  have hL0 : 0 ≤ L := le_trans hw (le_of_lt hwL)
  have hfix := limit_fixed F 1 c L hcont (fun n => (hprop n).1) ⟨hL0,hL1⟩ ht
  have hLeq : L = 1 := by
    by_contra hn
    have hLlt : L < 1 := lt_of_le_of_ne hL1 hn
    have hstrict := hgt L ⟨hwL,hLlt⟩
    linarith
  change Tendsto q atTop (nhds L) at ht
  rw [hLeq] at ht
  exact ht

end DvOrbitCodex

open Set Filter Function
namespace DvPhaseAssemblyCodex

abbrev ZeroConvergence : Prop :=
 ∀ (F : ℝ → ℝ) (u : ℝ), 0 < u → u ≤ 1 →
    Set.MapsTo F (Icc 0 u) (Icc 0 u) → F 0 = 0 →
    ContinuousOn F (Icc 0 u) → (∀ x ∈ Ioo (0:ℝ) u, F x < x) →
    ∀ c ∈ Ioo (0:ℝ) u, Filter.Tendsto (fun n : ℕ => (F^[n]) c) Filter.atTop (nhds 0)

abbrev OneConvergence : Prop :=
 ∀ (F : ℝ → ℝ) (w : ℝ), 0 ≤ w → w < 1 →
    Set.MapsTo F (Icc 0 1) (Icc 0 1) → ContinuousOn F (Icc 0 1) → F 1 = 1 →
    (∀ x ∈ Ioo w 1, x < F x) →
    ∀ c ∈ Ioo w 1, Filter.Tendsto (fun n : ℕ => (F^[n]) c) Filter.atTop (nhds 1)

theorem maps_initial (H : SeriesParallelTree) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hu : dv_sp_concurrence_eval H u = u) :
    Set.MapsTo (dv_sp_concurrence_eval H) (Icc 0 u) (Icc 0 u) := by
  intro c hc
  have hunit : c ∈ Icc (0:ℝ) 1 := ⟨hc.1, le_trans hc.2 hu1⟩
  have hv := DvBridgeOneCodex.eval_closed H c hunit
  have hm := DvBridgeOneCodex.eval_mono H hunit ⟨hu0,hu1⟩ hc.2
  rw [hu] at hm
  exact ⟨hv.1,hm⟩

theorem below_zero (z : ZeroConvergence) (H : SeriesParallelTree) (u : ℝ)
    (hu : 0 < u) (hu1 : u ≤ 1) (hfix : dv_sp_concurrence_eval H u = u)
    (hlt : ∀ c ∈ Ioo (0:ℝ) u, dv_sp_concurrence_eval H c < c)
    (c : ℝ) (hc : c ∈ Ioo (0:ℝ) u) :
    Tendsto (fun n : ℕ => ((dv_sp_concurrence_eval H)^[n]) c) atTop (nhds 0) := by
  exact z _ u hu hu1 (maps_initial H u hu.le hu1 hfix) (DvBridgeOneCodex.eval_zero H)
    (DvSaturateWork.eval_continuous H).continuousOn hlt c hc

theorem above_finite (o : OneConvergence) (H : SeriesParallelTree)
    (hb : sp_tree_terminal_bridge_count H = 0) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w < 1)
    (hgt : ∀ c ∈ Ioo w 1, c < dv_sp_concurrence_eval H c)
    (c : ℝ) (hc : c ∈ Ioo w 1) : ∃ n : ℕ, ((dv_sp_concurrence_eval H)^[n]) c = 1 := by
  let F := dv_sp_concurrence_eval H
  have hmap : MapsTo F (Icc 0 1) (Icc 0 1) := fun c hc => DvBridgeOneCodex.eval_closed H c hc
  have hcont : ContinuousOn F (Icc 0 1) := (DvSaturateWork.eval_continuous H).continuousOn
  have hone : F 1 = 1 := DvSaturateWork.eval_one H
  have hlim := o F w hw0 hw1 hmap hcont hone hgt c hc
  obtain ⟨s,hs0,hs1,hs⟩ := dv_sp_bridge_count_zero_saturates H hb
  have hev : ∀ᶠ n : ℕ in atTop, s < (F^[n]) c := hlim.eventually (eventually_gt_nhds hs1)
  obtain ⟨n,hn⟩ := hev.exists
  have hiter : ∀ n : ℕ, (F^[n]) c ∈ Icc (0:ℝ) 1 := by
    intro n
    induction n with
    | zero => exact ⟨le_trans hw0 (le_of_lt hc.1), hc.2.le⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hmap ih
  refine ⟨n+1, ?_⟩
  rw [Function.iterate_succ_apply']
  exact hs _ ⟨hn.le,(hiter n).2⟩

theorem classify (z : ZeroConvergence) (o : OneConvergence)
    (direct : ∀ H : SeriesParallelTree, sp_tree_terminal_bridge_count H = 0 →
      sp_tree_min_path_len H = 1 → ∀ c ∈ Ioo (0:ℝ) 1, c < dv_sp_concurrence_eval H c)
    (H : SeriesParallelTree) :
    let F := dv_sp_concurrence_eval H
    let b := sp_tree_terminal_bridge_count H
    let d := sp_tree_min_path_len H
    (b = 0 → 2 ≤ d → ∃ r ∈ Ioo (0 : ℝ) 1, F r = r ∧
      (∀ c ∈ Ioo 0 r, F c < c ∧ Tendsto (fun n : ℕ => (F^[n]) c) atTop (nhds 0)) ∧
      (∀ c ∈ Ioo r 1, c < F c ∧ ∃ n : ℕ, (F^[n]) c = 1)) ∧
    (b = 0 → d = 1 → ∀ c ∈ Ioo (0 : ℝ) 1, c < F c ∧ ∃ n : ℕ, (F^[n]) c = 1) ∧
    (b = 1 → ∃ s ∈ Ico (0 : ℝ) 1,
      (∀ c ∈ Icc s 1, F c = c) ∧
      (∀ c ∈ Ioo 0 s, F c < c ∧ Tendsto (fun n : ℕ => (F^[n]) c) atTop (nhds 0))) ∧
    (2 ≤ b → ∀ c ∈ Ioo (0 : ℝ) 1, F c < c ∧ Tendsto (fun n : ℕ => (F^[n]) c) atTop (nhds 0)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hb hd
    obtain ⟨r,hr,hfix,hleft,hright⟩ := dv_sp_bridge_zero_min_path_two H hb hd
    refine ⟨r,hr,hfix,?_,?_⟩
    · intro c hc
      exact ⟨hleft c hc, below_zero z H r hr.1 hr.2.le hfix hleft c hc⟩
    · intro c hc
      exact ⟨hright c hc, above_finite o H hb r hr.1.le hr.2 hright c hc⟩
  · intro hb hd c hc
    have hg := direct H hb hd
    exact ⟨hg c hc, above_finite o H hb 0 le_rfl (by norm_num) hg c hc⟩
  · intro hb
    obtain ⟨s,hs0,hs1,hfix,hleft⟩ := dv_sp_bridge_count_one H hb
    refine ⟨s,⟨hs0,hs1⟩,hfix,?_⟩
    intro c hc
    have hspos : 0 < s := lt_trans hc.1 hc.2
    exact ⟨hleft c hc, below_zero z H s hspos hs1.le (hfix s ⟨le_rfl,hs1.le⟩) hleft c hc⟩
  · intro hb c hc
    have hleft := dv_sp_bridge_count_lt_id H hb
    exact ⟨hleft c hc, below_zero z H 1 (by norm_num) le_rfl (DvSaturateWork.eval_one H) hleft c hc⟩

end DvPhaseAssemblyCodex

theorem dv_sp_hierarchical_phase_classification (H : SeriesParallelTree) :
    let F := dv_sp_concurrence_eval H
    let b := sp_tree_terminal_bridge_count H
    let d := sp_tree_min_path_len H
    (b = 0 → 2 ≤ d → ∃ r ∈ Set.Ioo (0 : ℝ) 1, F r = r ∧
      (∀ c ∈ Set.Ioo 0 r, F c < c ∧
        Filter.Tendsto (fun n : ℕ => (F^[n]) c) Filter.atTop (nhds 0)) ∧
      (∀ c ∈ Set.Ioo r 1, c < F c ∧ ∃ n : ℕ, (F^[n]) c = 1)) ∧
    (b = 0 → d = 1 → ∀ c ∈ Set.Ioo (0 : ℝ) 1, c < F c ∧ ∃ n : ℕ, (F^[n]) c = 1) ∧
    (b = 1 → ∃ s ∈ Set.Ico (0 : ℝ) 1,
      (∀ c ∈ Set.Icc s 1, F c = c) ∧
      (∀ c ∈ Set.Ioo 0 s, F c < c ∧
        Filter.Tendsto (fun n : ℕ => (F^[n]) c) Filter.atTop (nhds 0))) ∧
    (2 ≤ b → ∀ c ∈ Set.Ioo (0 : ℝ) 1, F c < c ∧
      Filter.Tendsto (fun n : ℕ => (F^[n]) c) Filter.atTop (nhds 0)) := by
  exact DvPhaseAssemblyCodex.classify DvOrbitCodex.zero DvOrbitCodex.one dv_sp_bridge_zero_min_path_one H

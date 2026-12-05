import AFTD.Prelude
import AFTD.Kb.Tcs.DemandStripJob
import AFTD.Kb.Tcs.DemandStripArea
import AFTD.Kb.Tcs.DemandStripNarrowMax
import AFTD.Kb.Tcs.DemandStripOpt
import AFTD.Kb.Tcs.SchedulePeak
import AFTD.Kb.Tcs.IsValidSchedule
import AFTD.Kb.Tcs.ScheduleLoad
import AFTD.Kb.Tcs.G

/-!
# demand_strip_offline_bounds_le_opt

Topic: online_algorithms   Node: 9ea75de4f011

Provenance: helper lemma. arXiv:2612.06240 Section 1.1, Equation (1)

For every list of jobs jobs : List DemandStripJob, the total area demandStripArea jobs ≤ demandStripOpt jobs and the maximum narrow demand demandStripNarrowMax jobs ≤ demandStripOpt jobs, and consequently 2 * demandStripArea jobs + (5 / 3) * demandStripNarrowMax jobs ≤ (11 / 3) * demandStripOpt jobs.
-/

private lemma demand_strip_offline_bounds_le_opt_measurable (sched : List (DemandStripJob × ℝ)) :
    Measurable (scheduleLoad sched) := by
  induction sched with
  | nil =>
      have hz : scheduleLoad ([] : List (DemandStripJob × ℝ)) = fun _ => (0:ℝ) := by
        funext t; simp [scheduleLoad]
      rw [hz]; exact measurable_const
  | cons p rest ih =>
      have heq : scheduleLoad (p :: rest) =
          (fun t => (match p with | (j, s) => if s ≤ t ∧ t < s + j.w then j.h else 0) + scheduleLoad rest t) := by
        funext t
        simp [scheduleLoad, List.sum_cons]
      rw [heq]
      apply Measurable.add
      · obtain ⟨j, s⟩ := p
        show Measurable (fun t : ℝ => if s ≤ t ∧ t < s + j.w then j.h else 0)
        have hid : (fun t : ℝ => if s ≤ t ∧ t < s + j.w then j.h else 0)
            = (Set.Ico s (s + j.w)).indicator (fun _ => j.h) := by
          funext t; rw [Set.indicator_apply]; simp only [Set.mem_Ico]
        rw [hid]
        exact Measurable.indicator measurable_const measurableSet_Ico
      · exact ih

private lemma demand_strip_offline_bounds_le_opt_nonneg (sched : List (DemandStripJob × ℝ)) (t : ℝ) :
    0 ≤ scheduleLoad sched t := by
  unfold scheduleLoad
  apply List.sum_nonneg
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨⟨j, s⟩, hp, rfl⟩ := hx
  show 0 ≤ (if s ≤ t ∧ t < s + j.w then j.h else 0)
  split_ifs
  · exact le_of_lt j.hh_pos
  · exact le_refl 0

private lemma demand_strip_offline_bounds_le_opt_le_sum (sched : List (DemandStripJob × ℝ)) (t : ℝ) :
    scheduleLoad sched t ≤ (sched.map (fun p => p.1.h)).sum := by
  unfold scheduleLoad
  apply List.sum_le_sum
  intro p hp
  obtain ⟨j, s⟩ := p
  show (if s ≤ t ∧ t < s + j.w then j.h else 0) ≤ j.h
  split_ifs
  · exact le_refl _
  · exact le_of_lt j.hh_pos

private lemma demand_strip_offline_bounds_le_opt_norm_le (sched : List (DemandStripJob × ℝ)) (t : ℝ) :
    ‖scheduleLoad sched t‖ ≤ (sched.map (fun p => p.1.h)).sum := by
  rw [Real.norm_eq_abs, abs_of_nonneg (demand_strip_offline_bounds_le_opt_nonneg sched t)]
  exact demand_strip_offline_bounds_le_opt_le_sum sched t

private lemma demand_strip_offline_bounds_le_opt_integrable (sched : List (DemandStripJob × ℝ)) :
    MeasureTheory.Integrable (scheduleLoad sched) ((MeasureTheory.volume).restrict (Set.Icc (0:ℝ) 1)) := by
  have hfinite : MeasureTheory.IsFiniteMeasure ((MeasureTheory.volume).restrict (Set.Icc (0:ℝ) 1)) := by
    rw [MeasureTheory.isFiniteMeasure_restrict, Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  haveI := hfinite
  apply MeasureTheory.Integrable.of_bound (demand_strip_offline_bounds_le_opt_measurable sched).aestronglyMeasurable ((sched.map (fun p => p.1.h)).sum)
  filter_upwards with t
  exact demand_strip_offline_bounds_le_opt_norm_le sched t

private lemma demand_strip_offline_bounds_le_opt_term_setIntegral (j : DemandStripJob) (s : ℝ)
    (hs : 0 ≤ s) (hs1 : s + j.w ≤ 1) :
    ∫ t in Set.Icc (0:ℝ) 1, (if s ≤ t ∧ t < s + j.w then j.h else 0) = j.h * j.w := by
  have hmeas : MeasurableSet (Set.Ico s (s + j.w)) := measurableSet_Ico
  rw [show (fun t : ℝ => if s ≤ t ∧ t < s + j.w then j.h else 0)
        = (Set.Ico s (s + j.w)).indicator (fun _ => j.h) by
      funext t; rw [Set.indicator_apply]; simp only [Set.mem_Ico]]
  rw [MeasureTheory.setIntegral_indicator hmeas]
  have hsub : Set.Ico s (s + j.w) ⊆ Set.Icc 0 1 := by
    intro t ht; rw [Set.mem_Ico] at ht; constructor <;> linarith [ht.1, ht.2]
  rw [Set.inter_eq_right.mpr hsub]
  rw [MeasureTheory.setIntegral_const]
  rw [Real.volume_real_Ico]
  rw [max_eq_left (by linarith [j.hw_pos])]
  simp [smul_eq_mul]
  ring

private lemma demand_strip_offline_bounds_le_opt_setIntegral (sched : List (DemandStripJob × ℝ))
    (hval : ∀ p ∈ sched, 0 ≤ p.2 ∧ p.2 + p.1.w ≤ 1) :
    ∫ t in Set.Icc (0:ℝ) 1, scheduleLoad sched t = (sched.map (fun p => p.1.h * p.1.w)).sum := by
  revert hval
  induction sched with
  | nil =>
      intro hval
      simp [scheduleLoad]
  | cons p rest ih =>
      intro hval
      have hsplit : scheduleLoad (p :: rest) =
          (fun t => (match p with | (j, s) => if s ≤ t ∧ t < s + j.w then j.h else 0) + scheduleLoad rest t) := by
        funext t; simp [scheduleLoad, List.sum_cons]
      have hf : MeasureTheory.Integrable (fun t : ℝ => match p with | (j, s) => if s ≤ t ∧ t < s + j.w then j.h else 0)
          ((MeasureTheory.volume).restrict (Set.Icc (0:ℝ) 1)) := by
        have heq : (fun t : ℝ => match p with | (j, s) => if s ≤ t ∧ t < s + j.w then j.h else 0) = scheduleLoad [p] := by
          funext t; simp [scheduleLoad]
        rw [heq]; exact demand_strip_offline_bounds_le_opt_integrable [p]
      have hg : MeasureTheory.Integrable (scheduleLoad rest) ((MeasureTheory.volume).restrict (Set.Icc (0:ℝ) 1)) :=
        demand_strip_offline_bounds_le_opt_integrable rest
      rw [hsplit, MeasureTheory.integral_add hf hg]
      obtain ⟨j, s⟩ := p
      have hpval := hval (j, s) (List.mem_cons_self ..)
      rw [demand_strip_offline_bounds_le_opt_term_setIntegral j s hpval.1 hpval.2]
      rw [ih (fun q hq => hval q (List.mem_cons_of_mem _ hq))]
      simp only [List.map_cons, List.sum_cons]

private lemma demand_strip_offline_bounds_le_opt_bddAbove (sched : List (DemandStripJob × ℝ)) :
    BddAbove {x : ℝ | ∃ t ∈ Set.Icc (0:ℝ) 1, scheduleLoad sched t = x} := by
  refine ⟨(sched.map (fun p => p.1.h)).sum, ?_⟩
  rintro x ⟨t, ht, rfl⟩
  exact demand_strip_offline_bounds_le_opt_le_sum sched t

private lemma demand_strip_offline_bounds_le_opt_load_le_peak (sched : List (DemandStripJob × ℝ)) (t : ℝ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    scheduleLoad sched t ≤ schedulePeak sched := by
  unfold schedulePeak
  exact le_csSup (demand_strip_offline_bounds_le_opt_bddAbove sched) ⟨t, ht, rfl⟩

private lemma demand_strip_offline_bounds_le_opt_peak_nonneg (sched : List (DemandStripJob × ℝ)) :
    0 ≤ schedulePeak sched := by
  have h := demand_strip_offline_bounds_le_opt_load_le_peak sched 0 (by norm_num [Set.mem_Icc])
  have h0 : 0 ≤ scheduleLoad sched 0 := demand_strip_offline_bounds_le_opt_nonneg sched 0
  linarith

private lemma demand_strip_offline_bounds_le_opt_h_le_load (sched : List (DemandStripJob × ℝ))
    (j0 : DemandStripJob) (s0 : ℝ) (hp : (j0, s0) ∈ sched) : j0.h ≤ scheduleLoad sched s0 := by
  unfold scheduleLoad
  set g : DemandStripJob × ℝ → ℝ := fun x => match x with | (j, s) => if s ≤ s0 ∧ s0 < s + j.w then j.h else 0 with hg
  have hterm : g (j0, s0) = j0.h := by
    simp only [hg]
    rw [if_pos]
    exact ⟨le_refl s0, by linarith [j0.hw_pos]⟩
  have hmem : g (j0, s0) ∈ sched.map g := List.mem_map_of_mem hp
  have hall : ∀ x ∈ sched.map g, 0 ≤ x := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨p, hp', rfl⟩ := hx
    obtain ⟨j, s⟩ := p
    simp only [hg]
    show 0 ≤ (if s ≤ s0 ∧ s0 < s + j.w then j.h else 0)
    split_ifs
    · exact le_of_lt j.hh_pos
    · exact le_refl 0
  have := List.single_le_sum hall (g (j0, s0)) hmem
  rwa [hterm] at this

private lemma demand_strip_offline_bounds_le_opt_exists_pos (sched : List (DemandStripJob × ℝ))
    (j : DemandStripJob) (hj : j ∈ sched.map Prod.fst) : ∃ s, (j, s) ∈ sched := by
  rw [List.mem_map] at hj
  obtain ⟨⟨a, b⟩, hp, hfst⟩ := hj
  subst hfst
  exact ⟨b, hp⟩

private lemma demand_strip_offline_bounds_le_opt_narrowmax_le (jobs : List DemandStripJob) (M : ℝ)
    (hM : 0 ≤ M) (h : ∀ j ∈ jobs, j.w ≤ 1/2 → j.h ≤ M) :
    demandStripNarrowMax jobs ≤ M := by
  unfold demandStripNarrowMax
  revert h
  induction jobs with
  | nil =>
      intro h
      simpa using hM
  | cons a rest ih =>
      intro h
      rw [List.foldr_cons]
      by_cases hpa : a.w ≤ 1/2
      · rw [if_pos hpa]
        apply max_le
        · exact h a (List.mem_cons_self ..) hpa
        · apply ih
          intro b hb hpb
          exact h b (List.mem_cons_of_mem _ hb) hpb
      · rw [if_neg hpa]
        apply ih
        intro b hb hpb
        exact h b (List.mem_cons_of_mem _ hb) hpb

private lemma demand_strip_offline_bounds_le_opt_area_le_peak (jobs : List DemandStripJob)
    (sched : List (DemandStripJob × ℝ)) (hval : isValidSchedule jobs sched) :
    demandStripArea jobs ≤ schedulePeak sched := by
  have hA : demandStripArea jobs = ∫ t in Set.Icc (0:ℝ) 1, scheduleLoad sched t := by
    rw [demand_strip_offline_bounds_le_opt_setIntegral sched hval.2]
    unfold demandStripArea
    congr 1
    rw [← hval.1, List.map_map]
    apply List.map_congr_left
    intro p hp
    simp [mul_comm]
  rw [hA]
  have hle : ∫ t in Set.Icc (0:ℝ) 1, scheduleLoad sched t ≤ ∫ t in Set.Icc (0:ℝ) 1, schedulePeak sched := by
    apply MeasureTheory.integral_mono_ae
    · exact demand_strip_offline_bounds_le_opt_integrable sched
    · have hfinite : MeasureTheory.IsFiniteMeasure ((MeasureTheory.volume).restrict (Set.Icc (0:ℝ) 1)) := by
        rw [MeasureTheory.isFiniteMeasure_restrict, Real.volume_Icc]
        exact ENNReal.ofReal_ne_top
      haveI := hfinite
      exact MeasureTheory.integrable_const (schedulePeak sched)
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht
      exact demand_strip_offline_bounds_le_opt_load_le_peak sched t ht
  have hconst : ∫ t in Set.Icc (0:ℝ) 1, schedulePeak sched = schedulePeak sched := by
    rw [MeasureTheory.setIntegral_const, Real.volume_real_Icc]
    norm_num
  linarith [hle, hconst]

private lemma demand_strip_offline_bounds_le_opt_narrow_le_peak (jobs : List DemandStripJob)
    (sched : List (DemandStripJob × ℝ)) (hval : isValidSchedule jobs sched) :
    demandStripNarrowMax jobs ≤ schedulePeak sched := by
  apply demand_strip_offline_bounds_le_opt_narrowmax_le jobs (schedulePeak sched)
    (demand_strip_offline_bounds_le_opt_peak_nonneg sched)
  intro j hj hw
  have hjmem : j ∈ sched.map Prod.fst := by
    rw [hval.1]; exact hj
  obtain ⟨s0, hs0⟩ := demand_strip_offline_bounds_le_opt_exists_pos sched j hjmem
  have hval' := hval.2 (j, s0) hs0
  have hload : j.h ≤ scheduleLoad sched s0 :=
    demand_strip_offline_bounds_le_opt_h_le_load sched j s0 hs0
  have hsmem : s0 ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨hval'.1, ?_⟩
    linarith [hval'.2, j.hw_pos]
  have hpeak : scheduleLoad sched s0 ≤ schedulePeak sched :=
    demand_strip_offline_bounds_le_opt_load_le_peak sched s0 hsmem
  linarith

private lemma demand_strip_offline_bounds_le_opt_nonempty (jobs : List DemandStripJob) :
    {x : ℝ | ∃ sched, ∃ (_ : isValidSchedule jobs sched), schedulePeak sched = x}.Nonempty := by
  refine ⟨schedulePeak (jobs.map (fun j => (j, (0:ℝ)))), jobs.map (fun j => (j, (0:ℝ))), ?_, rfl⟩
  constructor
  · rw [List.map_map]
    have hcomp : (Prod.fst ∘ (fun j : DemandStripJob => (j, (0:ℝ)))) = id := by
      funext j; rfl
    rw [hcomp, List.map_id]
  · intro p hp
    rw [List.mem_map] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    refine ⟨le_refl 0, ?_⟩
    simpa using j.hw_le

/-- Total area and narrow maximum demand are bounded by offline OPT, giving 2A + (5/3)E_n ≤ (11/3)OPT. -/
theorem demand_strip_offline_bounds_le_opt (jobs : List DemandStripJob) :
    demandStripArea jobs ≤ demandStripOpt jobs ∧
    demandStripNarrowMax jobs ≤ demandStripOpt jobs ∧
    2 * demandStripArea jobs + (5 / 3) * demandStripNarrowMax jobs ≤ (11 / 3) * demandStripOpt jobs := by
  have hA : demandStripArea jobs ≤ demandStripOpt jobs := by
    unfold demandStripOpt
    apply le_csInf (demand_strip_offline_bounds_le_opt_nonempty jobs)
    intro x hx
    obtain ⟨sched, hval, rfl⟩ := hx
    exact demand_strip_offline_bounds_le_opt_area_le_peak jobs sched hval
  have hE : demandStripNarrowMax jobs ≤ demandStripOpt jobs := by
    unfold demandStripOpt
    apply le_csInf (demand_strip_offline_bounds_le_opt_nonempty jobs)
    intro x hx
    obtain ⟨sched, hval, rfl⟩ := hx
    exact demand_strip_offline_bounds_le_opt_narrow_le_peak jobs sched hval
  refine ⟨hA, hE, ?_⟩
  linarith [hA, hE]

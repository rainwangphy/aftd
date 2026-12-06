import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.CvEval
import AFTD.Kb.Physics.CvSpInverseWindowInput
import AFTD.Kb.Physics.CvNegativityHierarchicalUniqueTransitionSpMotifs
import AFTD.Kb.Physics.CvEvalZero
import AFTD.Kb.Physics.CvEvalOne
import AFTD.Kb.Physics.CvNegativityInteriorFixedPointExists
import AFTD.Kb.Physics.CvSpEvalStrictMonoOnUnit
import AFTD.Kb.Physics.CvSpEvalUniqueUnitPreimage
import AFTD.Kb.Physics.CvSpInverseOneGenerationPreimage

/-!
# cv_sp_inverse_window_orbit_dynamics

Topic: quantum_mechanics   Node: f92b6876833e

Provenance: helper lemma. Inverse-orbit dynamics in CV critical-window campaign OP-3076

For a binary series-parallel CV tree with an interior fixed point whose map lies strictly below the diagonal to its left and strictly above it to its right, every interior target has infimum-defined inverse-window inputs that begin at the target, stay interior, form an inverse orbit, and converge to the fixed point.
-/

lemma cv_sp_inverse_window_orbit_dynamics_mapsTo_Icc (H : SeriesParallelTree) :
    Set.MapsTo (cv_eval H) (Set.Icc 0 1) (Set.Icc 0 1) := by
  intro t ht
  have hmono := (cv_sp_eval_strict_mono_on_unit H).monotoneOn
  have h0 : 0 ∈ Set.Icc (0:ℝ) 1 := ⟨le_refl 0, by norm_num⟩
  have h1 : 1 ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, le_refl 1⟩
  have hle0 := hmono h0 ht ht.1
  have hle1 := hmono ht h1 ht.2
  rw [cv_eval_zero] at hle0
  rw [cv_eval_one] at hle1
  exact ⟨hle0, hle1⟩

lemma cv_sp_inverse_window_orbit_dynamics_iterate_strictMonoOn (H : SeriesParallelTree) (n : ℕ) :
    StrictMonoOn ((cv_eval H)^[n]) (Set.Icc 0 1) := by
  induction n with
  | zero =>
    intro a _ b _ hab
    exact hab
  | succ n ih =>
    intro a ha b hb hab
    rw [Function.iterate_succ, Function.comp_apply, Function.comp_apply]
    apply ih (cv_sp_inverse_window_orbit_dynamics_mapsTo_Icc H ha) (cv_sp_inverse_window_orbit_dynamics_mapsTo_Icc H hb)
    exact cv_sp_eval_strict_mono_on_unit H ha hb hab

lemma cv_sp_inverse_window_orbit_dynamics_iterate_preimage (H : SeriesParallelTree) (n : ℕ) (y x : ℝ)
    (hx : x ∈ Set.Icc 0 1) (hxy : (cv_eval H)^[n] x = y) :
    cv_sp_inverse_window_input H n y = x := by
  unfold cv_sp_inverse_window_input
  apply IsLeast.csInf_eq
  constructor
  · simp only [Set.mem_ofPred_eq]
    exact ⟨hx, le_of_eq hxy.symm⟩
  · intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    by_contra hn
    have hzx : z < x := lt_of_not_ge hn
    have := cv_sp_inverse_window_orbit_dynamics_iterate_strictMonoOn H n hz.1 hx hzx
    linarith [hz.2]

lemma cv_sp_inverse_window_orbit_dynamics_iterate_zero (H : SeriesParallelTree) (n : ℕ) :
    (cv_eval H)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ, Function.comp_apply, cv_eval_zero, ih]

lemma cv_sp_inverse_window_orbit_dynamics_iterate_one (H : SeriesParallelTree) (n : ℕ) :
    (cv_eval H)^[n] 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ, Function.comp_apply, cv_eval_one, ih]

lemma cv_sp_inverse_window_orbit_dynamics_iterate_continuousOn (H : SeriesParallelTree) (n : ℕ) :
    ContinuousOn ((cv_eval H)^[n]) (Set.Icc 0 1) := by
  induction n with
  | zero => exact continuousOn_id
  | succ n ih =>
    rw [Function.iterate_succ]
    have h1 := cv_negativity_interior_fixed_point_exists_cv_eval_continuousOn H
    exact ih.comp h1 (cv_sp_inverse_window_orbit_dynamics_mapsTo_Icc H)

lemma cv_sp_inverse_window_orbit_dynamics_input_prop (H : SeriesParallelTree) (n : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo 0 1) :
    cv_sp_inverse_window_input H n y ∈ Set.Ioo 0 1 ∧
    (cv_eval H)^[n] (cv_sp_inverse_window_input H n y) = y := by
  have hcont := cv_sp_inverse_window_orbit_dynamics_iterate_continuousOn H n
  have image := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hcont
  have hy' : y ∈ Set.Icc ((cv_eval H)^[n] 0) ((cv_eval H)^[n] 1) := by
    rw [cv_sp_inverse_window_orbit_dynamics_iterate_zero, cv_sp_inverse_window_orbit_dynamics_iterate_one]
    exact ⟨le_of_lt hy.1, le_of_lt hy.2⟩
  obtain ⟨x, hx, hxy⟩ := image hy'
  have hx_eq := cv_sp_inverse_window_orbit_dynamics_iterate_preimage H n y x hx hxy
  rw [hx_eq]
  refine ⟨⟨?_, ?_⟩, hxy⟩
  · cases hx.1.eq_or_lt with
    | inl h0 =>
      exfalso
      rw [← h0, cv_sp_inverse_window_orbit_dynamics_iterate_zero] at hxy
      linarith [hy.1]
    | inr h0 => exact h0
  · cases hx.2.eq_or_lt with
    | inl h1 =>
      exfalso
      rw [h1, cv_sp_inverse_window_orbit_dynamics_iterate_one] at hxy
      linarith [hy.2]
    | inr h1 => exact h1

lemma cv_sp_inverse_window_orbit_dynamics_input_step (H : SeriesParallelTree) (n : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo 0 1) :
    cv_eval H (cv_sp_inverse_window_input H (n+1) y) = cv_sp_inverse_window_input H n y := by
  obtain ⟨hx_ioo, hx_eq⟩ := cv_sp_inverse_window_orbit_dynamics_input_prop H (n+1) y hy
  have hx_icc : cv_sp_inverse_window_input H (n+1) y ∈ Set.Icc 0 1 := ⟨le_of_lt hx_ioo.1, le_of_lt hx_ioo.2⟩
  have heval_icc := cv_sp_inverse_window_orbit_dynamics_mapsTo_Icc H hx_icc
  rw [Function.iterate_succ, Function.comp_apply] at hx_eq
  exact (cv_sp_inverse_window_orbit_dynamics_iterate_preimage H n y (cv_eval H (cv_sp_inverse_window_input H (n+1) y)) heval_icc hx_eq).symm

lemma cv_sp_inverse_window_orbit_dynamics_step_lt (H : SeriesParallelTree) (r : ℝ)
    (hfix : cv_eval H r = r)
    (hless : ∀ t : ℝ, 0 < t → t < r → cv_eval H t < t)
    (hmore : ∀ t : ℝ, r < t → t < 1 → t < cv_eval H t)
    (a b : ℝ) (hb : b ∈ Set.Ioo 0 1) (hab : cv_eval H b = a) (ha : a < r) :
    b < r ∧ a < b := by
  have hb_lt_r : b < r := by
    rcases lt_trichotomy b r with hlt | heq | hgt
    · exact hlt
    · subst heq
      rw [hfix] at hab
      linarith
    · have := hmore b hgt hb.2
      linarith
  have ha_lt_b : a < b := by
    have := hless b hb.1 hb_lt_r
    linarith
  exact ⟨hb_lt_r, ha_lt_b⟩

lemma cv_sp_inverse_window_orbit_dynamics_step_gt (H : SeriesParallelTree) (r : ℝ)
    (hfix : cv_eval H r = r)
    (hless : ∀ t : ℝ, 0 < t → t < r → cv_eval H t < t)
    (hmore : ∀ t : ℝ, r < t → t < 1 → t < cv_eval H t)
    (a b : ℝ) (hb : b ∈ Set.Ioo 0 1) (hab : cv_eval H b = a) (ha : r < a) :
    r < b ∧ b < a := by
  have hb_gt_r : r < b := by
    rcases lt_trichotomy b r with hlt | heq | hgt
    · have := hless b hb.1 hlt
      linarith
    · subst heq
      rw [hfix] at hab
      linarith
    · exact hgt
  have hb_lt_a : b < a := by
    have := hmore b hb_gt_r hb.2
    linarith
  exact ⟨hb_gt_r, hb_lt_a⟩

lemma cv_sp_inverse_window_orbit_dynamics_step_eq (H : SeriesParallelTree) (r : ℝ)
    (hless : ∀ t : ℝ, 0 < t → t < r → cv_eval H t < t)
    (hmore : ∀ t : ℝ, r < t → t < 1 → t < cv_eval H t)
    (b : ℝ) (hb : b ∈ Set.Ioo 0 1) (hab : cv_eval H b = r) :
    b = r := by
  rcases lt_trichotomy b r with hlt | heq | hgt
  · have := hless b hb.1 hlt
    linarith
  · exact heq
  · have := hmore b hgt hb.2
    linarith

lemma cv_sp_inverse_window_orbit_dynamics_continuousAt (H : SeriesParallelTree) {L : ℝ} (hL : L ∈ Set.Ioo 0 1) :
    ContinuousAt (cv_eval H) L := by
  have hcont := cv_negativity_interior_fixed_point_exists_cv_eval_continuousOn H
  apply ContinuousOn.continuousAt hcont
  apply Filter.mem_of_superset (isOpen_Ioo.mem_nhds hL)
  exact Set.Ioo_subset_Icc_self

lemma cv_sp_inverse_window_orbit_dynamics_fixed_point_unique (H : SeriesParallelTree) (r : ℝ)
    (hless : ∀ t : ℝ, 0 < t → t < r → cv_eval H t < t)
    (hmore : ∀ t : ℝ, r < t → t < 1 → t < cv_eval H t)
    (L : ℝ) (hL : L ∈ Set.Ioo 0 1) (hfix : cv_eval H L = L) :
    L = r := by
  rcases lt_trichotomy L r with hlt | heq | hgt
  · have := hless L hL.1 hlt
    linarith
  · exact heq
  · have := hmore L hgt hL.2
    linarith

lemma cv_sp_inverse_window_orbit_dynamics_limit_fixed_point (H : SeriesParallelTree) (f : ℕ → ℝ) (L : ℝ)
    (hL : L ∈ Set.Ioo 0 1)
    (hf : Filter.Tendsto f Filter.atTop (nhds L))
    (hrec : ∀ n, cv_eval H (f (n+1)) = f n) :
    cv_eval H L = L := by
  have hcont := cv_sp_inverse_window_orbit_dynamics_continuousAt H hL
  have hf_shift : Filter.Tendsto (fun n => f (n + 1)) Filter.atTop (nhds L) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hf
  have hlim1 : Filter.Tendsto (fun n => cv_eval H (f (n + 1))) Filter.atTop (nhds (cv_eval H L)) :=
    hcont.tendsto.comp hf_shift
  have hlim2 : Filter.Tendsto (fun n => cv_eval H (f (n + 1))) Filter.atTop (nhds L) := by
    simpa only [hrec] using hf
  exact tendsto_nhds_unique hlim1 hlim2

open Filter in
theorem cv_sp_inverse_window_orbit_dynamics (H : SeriesParallelTree) (r y : ℝ)
    (hr : r ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) (hfix : cv_eval H r = r)
    (hless : ∀ t : ℝ, 0<t → t<r → cv_eval H t<t)
    (hmore : ∀ t : ℝ, r<t → t<1 → t<cv_eval H t) :
    cv_sp_inverse_window_input H 0 y = y ∧
    (∀ n : ℕ, cv_sp_inverse_window_input H n y ∈ Set.Ioo 0 1 ∧
      cv_eval H (cv_sp_inverse_window_input H (n+1) y) = cv_sp_inverse_window_input H n y) ∧
    Tendsto (fun n : ℕ => cv_sp_inverse_window_input H n y) atTop (nhds r) := by
  have h0 : cv_sp_inverse_window_input H 0 y = y := by
    unfold cv_sp_inverse_window_input
    simp only [Function.iterate_zero, id_eq]
    apply IsLeast.csInf_eq
    constructor
    · simp only [Set.mem_ofPred_eq]
      exact ⟨⟨le_of_lt hy.1, le_of_lt hy.2⟩, le_refl y⟩
    · intro z hz
      simp only [Set.mem_ofPred_eq] at hz
      exact hz.2
  have hstep : ∀ n : ℕ, cv_sp_inverse_window_input H n y ∈ Set.Ioo 0 1 ∧
      cv_eval H (cv_sp_inverse_window_input H (n+1) y) = cv_sp_inverse_window_input H n y := by
    intro n
    exact ⟨(cv_sp_inverse_window_orbit_dynamics_input_prop H n y hy).1,
           cv_sp_inverse_window_orbit_dynamics_input_step H n y hy⟩
  refine ⟨h0, hstep, ?_⟩
  set f := fun n : ℕ => cv_sp_inverse_window_input H n y
  have hf_ioo : ∀ n, f n ∈ Set.Ioo 0 1 := fun n => (hstep n).1
  have hrec : ∀ n, cv_eval H (f (n + 1)) = f n := fun n => (hstep n).2
  rcases lt_trichotomy y r with hlt | heq | hgt
  · have hf0 : f 0 < r := by
      change cv_sp_inverse_window_input H 0 y < r
      rw [h0]
      exact hlt
    have h_prop : ∀ n, f n < r ∧ f n < f (n + 1) := by
      intro n
      induction n with
      | zero =>
        have := cv_sp_inverse_window_orbit_dynamics_step_lt H r hfix hless hmore (f 0) (f 1) (hf_ioo 1) (hrec 0) hf0
        exact ⟨hf0, this.2⟩
      | succ n ih =>
        have h1 : f (n + 1) < r := (cv_sp_inverse_window_orbit_dynamics_step_lt H r hfix hless hmore (f n) (f (n + 1)) (hf_ioo (n + 1)) (hrec n) ih.1).1
        have h2 := cv_sp_inverse_window_orbit_dynamics_step_lt H r hfix hless hmore (f (n + 1)) (f (n + 2)) (hf_ioo (n + 2)) (hrec (n + 1)) h1
        exact ⟨h1, h2.2⟩
    have hmono : Monotone f := monotone_nat_of_le_succ (fun n => le_of_lt (h_prop n).2)
    have hbdd : BddAbove (Set.range f) := ⟨r, by rintro - ⟨n, rfl⟩; exact le_of_lt (h_prop n).1⟩
    have htend := tendsto_atTop_ciSup hmono hbdd
    set L := ⨆ n, f n
    have hL_le : L ≤ r := ciSup_le (fun n => le_of_lt (h_prop n).1)
    have hf0_le_L : f 0 ≤ L := le_ciSup hbdd 0
    have hL_ioo : L ∈ Set.Ioo 0 1 := ⟨lt_of_lt_of_le (hf_ioo 0).1 hf0_le_L, lt_of_le_of_lt hL_le hr.2⟩
    have hL_fix : cv_eval H L = L := cv_sp_inverse_window_orbit_dynamics_limit_fixed_point H f L hL_ioo htend hrec
    have hL_eq_r : L = r := cv_sp_inverse_window_orbit_dynamics_fixed_point_unique H r hless hmore L hL_ioo hL_fix
    rw [hL_eq_r] at htend
    exact htend
  · have hf0 : f 0 = r := by
      change cv_sp_inverse_window_input H 0 y = r
      rw [h0, heq]
    have h_eq : ∀ n, f n = r := by
      intro n
      induction n with
      | zero => exact hf0
      | succ n ih =>
        have hs := hrec n
        rw [ih] at hs
        exact cv_sp_inverse_window_orbit_dynamics_step_eq H r hless hmore (f (n + 1)) (hf_ioo (n + 1)) hs
    have : f = fun _ => r := funext h_eq
    rw [this]
    exact tendsto_const_nhds
  · have hf0 : r < f 0 := by
      change r < cv_sp_inverse_window_input H 0 y
      rw [h0]
      exact hgt
    have h_prop : ∀ n, r < f n ∧ f (n + 1) < f n := by
      intro n
      induction n with
      | zero =>
        have := cv_sp_inverse_window_orbit_dynamics_step_gt H r hfix hless hmore (f 0) (f 1) (hf_ioo 1) (hrec 0) hf0
        exact ⟨hf0, this.2⟩
      | succ n ih =>
        have h1 : r < f (n + 1) := (cv_sp_inverse_window_orbit_dynamics_step_gt H r hfix hless hmore (f n) (f (n + 1)) (hf_ioo (n + 1)) (hrec n) ih.1).1
        have h2 := cv_sp_inverse_window_orbit_dynamics_step_gt H r hfix hless hmore (f (n + 1)) (f (n + 2)) (hf_ioo (n + 2)) (hrec (n + 1)) h1
        exact ⟨h1, h2.2⟩
    have hanti : Antitone f := antitone_nat_of_succ_le (fun n => le_of_lt (h_prop n).2)
    have hbdd : BddBelow (Set.range f) := ⟨r, by rintro - ⟨n, rfl⟩; exact le_of_lt (h_prop n).1⟩
    have htend := tendsto_atTop_ciInf hanti hbdd
    set L := ⨅ n, f n
    have hL_ge : r ≤ L := le_ciInf (fun n => le_of_lt (h_prop n).1)
    have hL_le_f0 : L ≤ f 0 := ciInf_le hbdd 0
    have hL_ioo : L ∈ Set.Ioo 0 1 := ⟨lt_of_lt_of_le hr.1 hL_ge, lt_of_le_of_lt hL_le_f0 (hf_ioo 0).2⟩
    have hL_fix : cv_eval H L = L := cv_sp_inverse_window_orbit_dynamics_limit_fixed_point H f L hL_ioo htend hrec
    have hL_eq_r : L = r := cv_sp_inverse_window_orbit_dynamics_fixed_point_unique H r hless hmore L hL_ioo hL_fix
    rw [hL_eq_r] at htend
    exact htend

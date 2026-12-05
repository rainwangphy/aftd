import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.SpTreeMinPathLen
import AFTD.Kb.Physics.SpTreeMinCutSize
import AFTD.Kb.Physics.CvEval
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.CvParallel
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cv_negativity_interior_fixed_point_exists

Topic: quantum_mechanics   Node: e4a6671ffcbc

Provenance: formalization of a published result. Source: arXiv:2612.01750, Corollary 4.28

For every finite binary series-parallel reduction tree H with minimum path length at least two and minimum terminal cut size at least two, there exists a real number t_H with 0 < t_H < 1 such that cv_eval H t_H = t_H.
-/

lemma cv_negativity_interior_fixed_point_exists_min_path_len_pos (H : SeriesParallelTree) :
    1 ≤ sp_tree_min_path_len H := by
  induction H with
  | leaf => rfl
  | series t1 t2 ih1 ih2 =>
    dsimp [sp_tree_min_path_len]
    linarith
  | parallel t1 t2 ih1 ih2 =>
    dsimp [sp_tree_min_path_len]
    exact le_min ih1 ih2

lemma cv_negativity_interior_fixed_point_exists_min_cut_size_pos (H : SeriesParallelTree) :
    1 ≤ sp_tree_min_cut_size H := by
  induction H with
  | leaf => rfl
  | series t1 t2 ih1 ih2 =>
    dsimp [sp_tree_min_cut_size]
    exact le_min ih1 ih2
  | parallel t1 t2 ih1 ih2 =>
    dsimp [sp_tree_min_cut_size]
    linarith

lemma cv_negativity_interior_fixed_point_exists_cv_parallel_den_pos {a b : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    0 < max a b + (1 - a) * (1 - b) := by
  have hnum : 0 ≤ max a b := le_trans ha.1 (le_max_left a b)
  by_cases h : max a b = 0
  · have ha0 : a = 0 := le_antisymm (le_trans (le_max_left a b) (le_of_eq h)) ha.1
    have hb0 : b = 0 := le_antisymm (le_trans (le_max_right a b) (le_of_eq h)) hb.1
    subst ha0 hb0; norm_num
  · have : 0 < max a b := lt_of_le_of_ne hnum (Ne.symm h)
    have hprod : 0 ≤ (1 - a) * (1 - b) := mul_nonneg (by linarith [ha.2]) (by linarith [hb.2])
    linarith

lemma cv_negativity_interior_fixed_point_exists_cv_parallel_mem_Icc {a b : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    cv_parallel a b ∈ Set.Icc (0:ℝ) 1 := by
  dsimp [cv_parallel]
  have hnum : 0 ≤ max a b := le_trans ha.1 (le_max_left a b)
  have hden_pos := cv_negativity_interior_fixed_point_exists_cv_parallel_den_pos ha hb
  constructor
  · exact div_nonneg hnum (le_of_lt hden_pos)
  · rw [div_le_one hden_pos]
    have hprod : 0 ≤ (1 - a) * (1 - b) := mul_nonneg (by linarith [ha.2]) (by linarith [hb.2])
    linarith

lemma cv_negativity_interior_fixed_point_exists_cv_eval_mem_Icc (H : SeriesParallelTree) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : cv_eval H t ∈ Set.Icc (0:ℝ) 1 := by
  induction H with
  | leaf => exact ht
  | series t1 t2 ih1 ih2 =>
    dsimp [cv_eval]
    constructor
    · exact mul_nonneg ih1.1 ih2.1
    · nlinarith [ih1.1, ih1.2, ih2.1, ih2.2]
  | parallel t1 t2 ih1 ih2 =>
    dsimp [cv_eval]
    exact cv_negativity_interior_fixed_point_exists_cv_parallel_mem_Icc ih1 ih2

lemma cv_negativity_interior_fixed_point_exists_cv_eval_continuousOn (H : SeriesParallelTree) :
    ContinuousOn (cv_eval H) (Set.Icc (0:ℝ) 1) := by
  induction H with
  | leaf =>
    dsimp [cv_eval]
    exact continuousOn_id
  | series t1 t2 ih1 ih2 =>
    dsimp [cv_eval]
    exact ih1.mul ih2
  | parallel t1 t2 ih1 ih2 =>
    dsimp [cv_eval, cv_parallel]
    have hnum : ContinuousOn (fun t => max (cv_eval t1 t) (cv_eval t2 t)) (Set.Icc 0 1) :=
      ih1.sup ih2
    have hden1 : ContinuousOn (fun t => (1 - cv_eval t1 t) * (1 - cv_eval t2 t)) (Set.Icc 0 1) :=
      (continuousOn_const.sub ih1).mul (continuousOn_const.sub ih2)
    have hden : ContinuousOn (fun t => max (cv_eval t1 t) (cv_eval t2 t) +
        (1 - cv_eval t1 t) * (1 - cv_eval t2 t)) (Set.Icc 0 1) :=
      hnum.add hden1
    have hne : ∀ t ∈ Set.Icc (0:ℝ) 1,
        max (cv_eval t1 t) (cv_eval t2 t) + (1 - cv_eval t1 t) * (1 - cv_eval t2 t) ≠ 0 := by
      intro t ht
      exact ne_of_gt (cv_negativity_interior_fixed_point_exists_cv_parallel_den_pos
        (cv_negativity_interior_fixed_point_exists_cv_eval_mem_Icc t1 ht)
        (cv_negativity_interior_fixed_point_exists_cv_eval_mem_Icc t2 ht))
    exact hnum.div hden hne

lemma cv_negativity_interior_fixed_point_exists_cv_parallel_den_ge_fourth
    {a b : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 1/2) (hb2 : b ≤ 1/2) :
    (1:ℝ)/4 ≤ max a b + (1 - a) * (1 - b) := by
  have : (1:ℝ)/2 ≤ 1 - a := by linarith
  have : (1:ℝ)/2 ≤ 1 - b := by linarith
  have : (1:ℝ)/4 ≤ (1 - a) * (1 - b) := by nlinarith
  have : 0 ≤ max a b := le_trans ha0 (le_max_left a b)
  linarith

lemma cv_negativity_interior_fixed_point_exists_cv_parallel_le_four_mul_max
    {a b : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 1/2) (hb2 : b ≤ 1/2) :
    cv_parallel a b ≤ 4 * max a b := by
  dsimp [cv_parallel]
  have hden := cv_negativity_interior_fixed_point_exists_cv_parallel_den_ge_fourth ha0 ha2 hb2
  have hnum : 0 ≤ max a b := le_trans ha0 (le_max_left a b)
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma cv_negativity_interior_fixed_point_exists_le_pow (H : SeriesParallelTree) :
    ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), δ ≤ 1 ∧
      ∀ t, 0 ≤ t → t ≤ δ → cv_eval H t ≤ C * t ^ (sp_tree_min_path_len H) := by
  induction H with
  | leaf =>
    refine ⟨1, by norm_num, 1, by norm_num, le_rfl, ?_⟩
    intro t ht0 _
    dsimp [cv_eval, sp_tree_min_path_len]
    rw [pow_one, one_mul]
  | series t1 t2 ih1 ih2 =>
    obtain ⟨C1, hC1, δ1, hδ1, hδ1_le, hle1⟩ := ih1
    obtain ⟨C2, hC2, δ2, hδ2, hδ2_le, hle2⟩ := ih2
    refine ⟨C1 * C2, mul_pos hC1 hC2, min δ1 δ2, lt_min hδ1 hδ2, le_trans (min_le_left δ1 δ2) hδ1_le, ?_⟩
    intro t ht0 htδ
    dsimp [cv_eval, sp_tree_min_path_len]
    have ht1 : t ≤ δ1 := le_trans htδ (min_le_left δ1 δ2)
    have ht2 : t ≤ δ2 := le_trans htδ (min_le_right δ1 δ2)
    have h1 := hle1 t ht0 ht1
    have h2 := hle2 t ht0 ht2
    have heval2_nonneg : 0 ≤ cv_eval t2 t :=
      (cv_negativity_interior_fixed_point_exists_cv_eval_mem_Icc t2 ⟨ht0, le_trans ht2 hδ2_le⟩).1
    have _hmul := mul_le_mul h1 h2 heval2_nonneg (by nlinarith [pow_nonneg ht0 (sp_tree_min_path_len t1)])
    rw [pow_add]
    nlinarith
  | parallel t1 t2 ih1 ih2 =>
    obtain ⟨C1, hC1, δ1, hδ1, hδ1_le, hle1⟩ := ih1
    obtain ⟨C2, hC2, δ2, hδ2, _, hle2⟩ := ih2
    set C := 4 * max C1 C2
    have hC : 0 < C := by
      have : 0 < max C1 C2 := lt_max_of_lt_left hC1
      linarith
    set δ := min (min δ1 δ2) (min (1 / (2 * C1)) (1 / (2 * C2)))
    have hδ : 0 < δ := by
      have h1 : 0 < 1 / (2 * C1) := one_div_pos.mpr (by linarith)
      have h2 : 0 < 1 / (2 * C2) := one_div_pos.mpr (by linarith)
      exact lt_min (lt_min hδ1 hδ2) (lt_min h1 h2)
    have hδ_le : δ ≤ 1 := by
      have : δ ≤ δ1 := le_trans (min_le_left (min δ1 δ2) _) (min_le_left δ1 δ2)
      exact le_trans this hδ1_le
    refine ⟨C, hC, δ, hδ, hδ_le, ?_⟩
    intro t ht0 htδ
    have htδ1 : t ≤ δ1 := le_trans htδ (le_trans (min_le_left (min δ1 δ2) _) (min_le_left δ1 δ2))
    have htδ2 : t ≤ δ2 := le_trans htδ (le_trans (min_le_left (min δ1 δ2) _) (min_le_right δ1 δ2))
    have ht1_C1 : t ≤ 1 / (2 * C1) :=
      le_trans htδ (le_trans (min_le_right (min δ1 δ2) _) (min_le_left _ _))
    have ht1_C2 : t ≤ 1 / (2 * C2) :=
      le_trans htδ (le_trans (min_le_right (min δ1 δ2) _) (min_le_right _ _))
    have ht1 : t ≤ 1 := le_trans htδ hδ_le
    have ha_mem := cv_negativity_interior_fixed_point_exists_cv_eval_mem_Icc t1 ⟨ht0, ht1⟩
    have ha_le := hle1 t ht0 htδ1
    have hb_le := hle2 t ht0 htδ2
    have hp1 := cv_negativity_interior_fixed_point_exists_min_path_len_pos t1
    have hp2 := cv_negativity_interior_fixed_point_exists_min_path_len_pos t2
    have htp1 : t ^ (sp_tree_min_path_len t1) ≤ t := by
      calc t ^ (sp_tree_min_path_len t1) ≤ t ^ 1 := pow_le_pow_of_le_one ht0 ht1 hp1
      _ = t := pow_one t
    have htp2 : t ^ (sp_tree_min_path_len t2) ≤ t := by
      calc t ^ (sp_tree_min_path_len t2) ≤ t ^ 1 := pow_le_pow_of_le_one ht0 ht1 hp2
      _ = t := pow_one t
    have ha_half : cv_eval t1 t ≤ 1 / 2 := by
      have _h1 : cv_eval t1 t ≤ C1 * t := le_trans ha_le (mul_le_mul_of_nonneg_left htp1 (le_of_lt hC1))
      have _h2 : t * (2 * C1) ≤ 1 := (le_div_iff₀ (by linarith : (0:ℝ) < 2 * C1)).mp ht1_C1
      nlinarith
    have hb_half : cv_eval t2 t ≤ 1 / 2 := by
      have _h1 : cv_eval t2 t ≤ C2 * t := le_trans hb_le (mul_le_mul_of_nonneg_left htp2 (le_of_lt hC2))
      have _h2 : t * (2 * C2) ≤ 1 := (le_div_iff₀ (by linarith : (0:ℝ) < 2 * C2)).mp ht1_C2
      nlinarith
    have _hpar_le := cv_negativity_interior_fixed_point_exists_cv_parallel_le_four_mul_max ha_mem.1 ha_half hb_half
    dsimp [cv_eval, sp_tree_min_path_len]
    have hmin1 : min (sp_tree_min_path_len t1) (sp_tree_min_path_len t2) ≤ sp_tree_min_path_len t1 :=
      min_le_left _ _
    have hmin2 : min (sp_tree_min_path_len t1) (sp_tree_min_path_len t2) ≤ sp_tree_min_path_len t2 :=
      min_le_right _ _
    have ht_pow1 : t ^ (sp_tree_min_path_len t1) ≤ t ^ (min (sp_tree_min_path_len t1) (sp_tree_min_path_len t2)) :=
      pow_le_pow_of_le_one ht0 ht1 hmin1
    have ht_pow2 : t ^ (sp_tree_min_path_len t2) ≤ t ^ (min (sp_tree_min_path_len t1) (sp_tree_min_path_len t2)) :=
      pow_le_pow_of_le_one ht0 ht1 hmin2
    have ha_le_max : cv_eval t1 t ≤ max C1 C2 * t ^ (min (sp_tree_min_path_len t1) (sp_tree_min_path_len t2)) := by
      have : C1 * t ^ (sp_tree_min_path_len t1) ≤ max C1 C2 * t ^ (sp_tree_min_path_len t1) :=
        mul_le_mul_of_nonneg_right (le_max_left C1 C2) (pow_nonneg ht0 _)
      have : max C1 C2 * t ^ (sp_tree_min_path_len t1) ≤ max C1 C2 * t ^ (min (sp_tree_min_path_len t1) (sp_tree_min_path_len t2)) :=
        mul_le_mul_of_nonneg_left ht_pow1 (le_trans (le_of_lt hC1) (le_max_left C1 C2))
      linarith
    have hb_le_max : cv_eval t2 t ≤ max C1 C2 * t ^ (min (sp_tree_min_path_len t1) (sp_tree_min_path_len t2)) := by
      have : C2 * t ^ (sp_tree_min_path_len t2) ≤ max C1 C2 * t ^ (sp_tree_min_path_len t2) :=
        mul_le_mul_of_nonneg_right (le_max_right C1 C2) (pow_nonneg ht0 _)
      have : max C1 C2 * t ^ (sp_tree_min_path_len t2) ≤ max C1 C2 * t ^ (min (sp_tree_min_path_len t1) (sp_tree_min_path_len t2)) :=
        mul_le_mul_of_nonneg_left ht_pow2 (le_trans (le_of_lt hC2) (le_max_right C1 C2))
      linarith
    have _hmax_le : max (cv_eval t1 t) (cv_eval t2 t) ≤ max C1 C2 * t ^ (min (sp_tree_min_path_len t1) (sp_tree_min_path_len t2)) :=
      max_le ha_le_max hb_le_max
    linarith

lemma cv_negativity_interior_fixed_point_exists_one_sub_cv_parallel {a b : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    1 - cv_parallel a b = (1 - a) * (1 - b) / (max a b + (1 - a) * (1 - b)) := by
  dsimp [cv_parallel]
  have hden_pos : 0 < max a b + (1 - a) * (1 - b) := by
    by_cases h : max a b = 0
    · have ha0 : a = 0 := le_antisymm (le_trans (le_max_left a b) (le_of_eq h)) ha.1
      have hb0 : b = 0 := le_antisymm (le_trans (le_max_right a b) (le_of_eq h)) hb.1
      subst ha0 hb0; norm_num
    · have hnum : 0 ≤ max a b := le_trans ha.1 (le_max_left a b)
      have : 0 < max a b := lt_of_le_of_ne hnum (Ne.symm h)
      have hprod : 0 ≤ (1 - a) * (1 - b) := mul_nonneg (by linarith [ha.2]) (by linarith [hb.2])
      linarith
  have hne : max a b + (1 - a) * (1 - b) ≠ 0 := ne_of_gt hden_pos
  rw [one_sub_div hne, add_sub_cancel_left]

lemma cv_negativity_interior_fixed_point_exists_one_sub_cv_parallel_le_two_mul
    {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (ha_half : 1 - a ≤ 1 / 2) :
    1 - cv_parallel a b ≤ 2 * ((1 - a) * (1 - b)) := by
  rw [cv_negativity_interior_fixed_point_exists_one_sub_cv_parallel ha hb]
  have _hnum_nonneg : 0 ≤ (1 - a) * (1 - b) :=
    mul_nonneg (by linarith [ha.2]) (by linarith [hb.2])
  have ha_ge : 1 / 2 ≤ a := by linarith
  have _hden_ge : (1:ℝ) / 2 ≤ max a b + (1 - a) * (1 - b) := by
    have : 1 / 2 ≤ max a b := le_trans ha_ge (le_max_left a b)
    linarith
  have hden_pos : 0 < max a b + (1 - a) * (1 - b) := by linarith
  rw [div_le_iff₀ hden_pos]
  nlinarith

lemma cv_negativity_interior_fixed_point_exists_one_sub_mul_le {a b : ℝ}
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) : 1 - a * b ≤ (1 - a) + (1 - b) := by
  have : 0 ≤ (1 - a) * (1 - b) := mul_nonneg (by linarith) (by linarith)
  linarith

lemma cv_negativity_interior_fixed_point_exists_cut_le_pow (H : SeriesParallelTree) :
    ∃ D > (0 : ℝ), ∃ ε > (0 : ℝ), ε ≤ 1 ∧
      ∀ s, 0 ≤ s → s ≤ ε → 1 - cv_eval H (1 - s) ≤ D * s ^ (sp_tree_min_cut_size H) := by
  induction H with
  | leaf =>
    refine ⟨1, by norm_num, 1, by norm_num, le_rfl, ?_⟩
    intro s _ _
    dsimp [cv_eval, sp_tree_min_cut_size]
    rw [sub_sub_cancel, pow_one, one_mul]
  | series t1 t2 ih1 ih2 =>
    obtain ⟨D1, hD1, ε1, hε1, hε1_le, hle1⟩ := ih1
    obtain ⟨D2, hD2, ε2, hε2, _, hle2⟩ := ih2
    refine ⟨D1 + D2, add_pos hD1 hD2, min ε1 ε2, lt_min hε1 hε2, le_trans (min_le_left ε1 ε2) hε1_le, ?_⟩
    intro s hs0 hsε
    dsimp [cv_eval, sp_tree_min_cut_size]
    have hs1 : s ≤ ε1 := le_trans hsε (min_le_left ε1 ε2)
    have hs2 : s ≤ ε2 := le_trans hsε (min_le_right ε1 ε2)
    have hs_one : s ≤ 1 := le_trans hs1 hε1_le
    have ht_mem : 1 - s ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have ha_mem := cv_negativity_interior_fixed_point_exists_cv_eval_mem_Icc t1 ht_mem
    have hb_mem := cv_negativity_interior_fixed_point_exists_cv_eval_mem_Icc t2 ht_mem
    have h1 := hle1 s hs0 hs1
    have h2 := hle2 s hs0 hs2
    have hmin1 : min (sp_tree_min_cut_size t1) (sp_tree_min_cut_size t2) ≤ sp_tree_min_cut_size t1 :=
      min_le_left _ _
    have hmin2 : min (sp_tree_min_cut_size t1) (sp_tree_min_cut_size t2) ≤ sp_tree_min_cut_size t2 :=
      min_le_right _ _
    have hs_pow1 : s ^ (sp_tree_min_cut_size t1) ≤ s ^ (min (sp_tree_min_cut_size t1) (sp_tree_min_cut_size t2)) :=
      pow_le_pow_of_le_one hs0 hs_one hmin1
    have hs_pow2 : s ^ (sp_tree_min_cut_size t2) ≤ s ^ (min (sp_tree_min_cut_size t1) (sp_tree_min_cut_size t2)) :=
      pow_le_pow_of_le_one hs0 hs_one hmin2
    have _hsub := cv_negativity_interior_fixed_point_exists_one_sub_mul_le ha_mem.2 hb_mem.2
    have _hD1_term : 1 - cv_eval t1 (1 - s) ≤ D1 * s ^ (min (sp_tree_min_cut_size t1) (sp_tree_min_cut_size t2)) :=
      le_trans h1 (mul_le_mul_of_nonneg_left hs_pow1 (le_of_lt hD1))
    have _hD2_term : 1 - cv_eval t2 (1 - s) ≤ D2 * s ^ (min (sp_tree_min_cut_size t1) (sp_tree_min_cut_size t2)) :=
      le_trans h2 (mul_le_mul_of_nonneg_left hs_pow2 (le_of_lt hD2))
    linarith
  | parallel t1 t2 ih1 ih2 =>
    obtain ⟨D1, hD1, ε1, hε1, hε1_le, hle1⟩ := ih1
    obtain ⟨D2, hD2, ε2, hε2, _, hle2⟩ := ih2
    set D := 2 * (D1 * D2)
    have hD : 0 < D := mul_pos (by norm_num) (mul_pos hD1 hD2)
    set ε := min (min ε1 ε2) (1 / (2 * D1))
    have hε : 0 < ε := lt_min (lt_min hε1 hε2) (one_div_pos.mpr (by linarith))
    have hε_le : ε ≤ 1 := le_trans (min_le_left (min ε1 ε2) _) (le_trans (min_le_left ε1 ε2) hε1_le)
    refine ⟨D, hD, ε, hε, hε_le, ?_⟩
    intro s hs0 hsε
    dsimp [cv_eval, sp_tree_min_cut_size]
    have hs1 : s ≤ ε1 := le_trans hsε (le_trans (min_le_left (min ε1 ε2) _) (min_le_left ε1 ε2))
    have hs2 : s ≤ ε2 := le_trans hsε (le_trans (min_le_left (min ε1 ε2) _) (min_le_right ε1 ε2))
    have hs_D1 : s ≤ 1 / (2 * D1) := le_trans hsε (min_le_right _ _)
    have hs_one : s ≤ 1 := le_trans hsε hε_le
    have ht_mem : 1 - s ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have ha_mem := cv_negativity_interior_fixed_point_exists_cv_eval_mem_Icc t1 ht_mem
    have hb_mem := cv_negativity_interior_fixed_point_exists_cv_eval_mem_Icc t2 ht_mem
    have h1 := hle1 s hs0 hs1
    have h2 := hle2 s hs0 hs2
    have hc1 := cv_negativity_interior_fixed_point_exists_min_cut_size_pos t1
    have hsp1 : s ^ (sp_tree_min_cut_size t1) ≤ s := by
      calc s ^ (sp_tree_min_cut_size t1) ≤ s ^ 1 := pow_le_pow_of_le_one hs0 hs_one hc1
      _ = s := pow_one s
    have ha_half : 1 - cv_eval t1 (1 - s) ≤ 1 / 2 := by
      have _hle_s : 1 - cv_eval t1 (1 - s) ≤ D1 * s :=
        le_trans h1 (mul_le_mul_of_nonneg_left hsp1 (le_of_lt hD1))
      have _hdiv : s * (2 * D1) ≤ 1 := (le_div_iff₀ (by linarith : (0:ℝ) < 2 * D1)).mp hs_D1
      nlinarith
    have _hpar_le := cv_negativity_interior_fixed_point_exists_one_sub_cv_parallel_le_two_mul ha_mem hb_mem ha_half
    have hpow : s ^ (sp_tree_min_cut_size t1) * s ^ (sp_tree_min_cut_size t2) =
        s ^ (sp_tree_min_cut_size t1 + sp_tree_min_cut_size t2) := by rw [← pow_add]
    have _hmul_le : (1 - cv_eval t1 (1 - s)) * (1 - cv_eval t2 (1 - s)) ≤
        (D1 * D2) * s ^ (sp_tree_min_cut_size t1 + sp_tree_min_cut_size t2) := by
      have hnonneg2 : 0 ≤ 1 - cv_eval t2 (1 - s) := by linarith [hb_mem.2]
      have : (1 - cv_eval t1 (1 - s)) * (1 - cv_eval t2 (1 - s)) ≤
          (D1 * s ^ (sp_tree_min_cut_size t1)) * (D2 * s ^ (sp_tree_min_cut_size t2)) := by
        apply mul_le_mul h1 h2 hnonneg2
        exact mul_nonneg (le_of_lt hD1) (pow_nonneg hs0 _)
      have : (D1 * s ^ (sp_tree_min_cut_size t1)) * (D2 * s ^ (sp_tree_min_cut_size t2)) =
          (D1 * D2) * s ^ (sp_tree_min_cut_size t1 + sp_tree_min_cut_size t2) := by
        rw [← hpow]; ring
      linarith
    linarith

/-- Every qualifying series-parallel tree has an interior fixed point in (0, 1). -/
theorem cv_negativity_interior_fixed_point_exists
    (H : SeriesParallelTree)
    (hpath : 2 ≤ sp_tree_min_path_len H)
    (hcut : 2 ≤ sp_tree_min_cut_size H) :
    ∃ t_H : ℝ, 0 < t_H ∧ t_H < 1 ∧ cv_eval H t_H = t_H := by
  have hcont := cv_negativity_interior_fixed_point_exists_cv_eval_continuousOn H
  obtain ⟨C, hC, δ, hδ, _, hle_path⟩ := cv_negativity_interior_fixed_point_exists_le_pow H
  obtain ⟨D, hD, ε, hε, _, hle_cut⟩ := cv_negativity_interior_fixed_point_exists_cut_le_pow H
  set t0 := min (min (δ / 2) (1 / (2 * C))) (1 / 4)
  have ht0_pos : 0 < t0 := by
    have : 0 < δ / 2 := by linarith
    have : 0 < 1 / (2 * C) := one_div_pos.mpr (by linarith)
    exact lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have ht0_le_δ : t0 ≤ δ := by
    have : t0 ≤ δ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have ht0_le_C : t0 ≤ 1 / (2 * C) :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have ht0_pow2 : t0 ^ (sp_tree_min_path_len H) ≤ t0 ^ 2 := by
    apply pow_le_pow_of_le_one (le_of_lt ht0_pos) (by linarith [min_le_right (min (δ / 2) (1 / (2 * C))) (1 / 4)]) hpath
  have hcv_t0 : cv_eval H t0 < t0 := by
    have h1 := hle_path t0 (le_of_lt ht0_pos) ht0_le_δ
    have h2 : C * t0 ^ (sp_tree_min_path_len H) ≤ C * t0 ^ 2 :=
      mul_le_mul_of_nonneg_left ht0_pow2 (le_of_lt hC)
    have _h3 : C * t0 ^ 2 = t0 * (C * t0) := by ring
    have _h4 : t0 * (2 * C) ≤ 1 := (le_div_iff₀ (by linarith : (0:ℝ) < 2 * C)).mp ht0_le_C
    have h5 : C * t0 ≤ 1 / 2 := by nlinarith
    have _h6 : t0 * (C * t0) ≤ t0 * (1 / 2) :=
      mul_le_mul_of_nonneg_left h5 (le_of_lt ht0_pos)
    have _h7 : t0 * (1 / 2) < t0 := by linarith
    linarith
  set s0 := min (min (ε / 2) (1 / (2 * D))) (1 / 4)
  have hs0_pos : 0 < s0 := by
    have : 0 < ε / 2 := by linarith
    have : 0 < 1 / (2 * D) := one_div_pos.mpr (by linarith)
    exact lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have hs0_le_ε : s0 ≤ ε := by
    have : s0 ≤ ε / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hs0_le_D : s0 ≤ 1 / (2 * D) :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hs0_pow2 : s0 ^ (sp_tree_min_cut_size H) ≤ s0 ^ 2 := by
    apply pow_le_pow_of_le_one (le_of_lt hs0_pos) (by linarith [min_le_right (min (ε / 2) (1 / (2 * D))) (1 / 4)]) hcut
  have hcv_s0 : 1 - cv_eval H (1 - s0) < s0 := by
    have h1 := hle_cut s0 (le_of_lt hs0_pos) hs0_le_ε
    have h2 : D * s0 ^ (sp_tree_min_cut_size H) ≤ D * s0 ^ 2 :=
      mul_le_mul_of_nonneg_left hs0_pow2 (le_of_lt hD)
    have _h3 : D * s0 ^ 2 = s0 * (D * s0) := by ring
    have _h4 : s0 * (2 * D) ≤ 1 := (le_div_iff₀ (by linarith : (0:ℝ) < 2 * D)).mp hs0_le_D
    have h5 : D * s0 ≤ 1 / 2 := by nlinarith
    have _h6 : s0 * (D * s0) ≤ s0 * (1 / 2) :=
      mul_le_mul_of_nonneg_left h5 (le_of_lt hs0_pos)
    have _h7 : s0 * (1 / 2) < s0 := by linarith
    linarith
  set t1 := 1 - s0
  have ht1_lt_one : t1 < 1 := by linarith
  have ht0_lt_t1 : t0 < t1 := by
    have : t0 ≤ 1 / 4 := min_le_right _ _
    have : s0 ≤ 1 / 4 := min_le_right _ _
    linarith
  have ht1_lt_cv : t1 < cv_eval H t1 := by linarith
  set f := fun t => cv_eval H t - t
  have hf_cont : ContinuousOn f (Set.Icc t0 t1) := by
    have hsub : Set.Icc t0 t1 ⊆ Set.Icc 0 1 := by
      intro x hx
      exact ⟨le_trans (le_of_lt ht0_pos) hx.1, le_trans hx.2 (le_of_lt ht1_lt_one)⟩
    exact (hcont.sub continuousOn_id).mono hsub
  have hf_t0 : f t0 < 0 := by dsimp [f]; linarith
  have hf_t1 : 0 < f t1 := by dsimp [f]; linarith
  have hmem : (0 : ℝ) ∈ Set.Ioo (f t0) (f t1) := ⟨hf_t0, hf_t1⟩
  obtain ⟨tH, htH_ioo, hftH⟩ := intermediate_value_Ioo (le_of_lt ht0_lt_t1) hf_cont hmem
  refine ⟨tH, lt_trans ht0_pos htH_ioo.1, lt_trans htH_ioo.2 ht1_lt_one, ?_⟩
  dsimp [f] at hftH
  linarith

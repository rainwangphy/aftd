import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.SpTreeMinPathLen
import AFTD.Kb.Physics.SpTreeMinCutSize
import AFTD.Kb.Physics.CvEval
import AFTD.Kb.Physics.CvDiamondMotifUniqueTransition
import AFTD.Kb.Physics.CvNegativityInteriorFixedPointExists
import AFTD.Kb.Physics.CvParallel

/-!
# cv_negativity_hierarchical_unique_transition_sp_motifs

Topic: quantum_mechanics   Node: a8f3fd1fa72f

Provenance: original. Related work: arXiv:2612.01750

For every finite binary series-parallel reduction tree H with minimum path length at least two and minimum terminal cut size at least two, there exists a real number t_H with 0 < t_H < 1 such that cv_eval H t_H = t_H, cv_eval H t < t for all 0 < t < t_H, and cv_eval H t > t for all t_H < t < 1.
-/

open SeriesParallelTree

namespace cv_negativity_hierarchical_unique_transition_sp_motifs

noncomputable def cvQ (H : SeriesParallelTree) (t : ℝ) : ℝ :=
  (cv_eval H t / (1 - cv_eval H t)) / (t / (1 - t))

theorem pos_lt_one (H : SeriesParallelTree) (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    0 < cv_eval H t ∧ cv_eval H t < 1 := by
  induction H with
  | leaf => simp [cv_eval]; exact ⟨h0, h1⟩
  | series x y ihx ihy =>
    obtain ⟨hx0, hx1⟩ := ihx
    obtain ⟨hy0, hy1⟩ := ihy
    simp only [cv_eval]
    refine ⟨mul_pos hx0 hy0, ?_⟩
    nlinarith [hx0, hx1, hy0, hy1]
  | parallel x y ihx ihy =>
    obtain ⟨hx0, hx1⟩ := ihx
    obtain ⟨hy0, hy1⟩ := ihy
    simp only [cv_eval]
    unfold cv_parallel
    have hm0 : 0 < max (cv_eval x t) (cv_eval y t) := lt_max_of_lt_left hx0
    have hm1 : max (cv_eval x t) (cv_eval y t) < 1 := max_lt hx1 hy1
    have hp : 0 < (1 - cv_eval x t) * (1 - cv_eval y t) := mul_pos (by linarith) (by linarith)
    have hden : 0 < max (cv_eval x t) (cv_eval y t) + (1 - cv_eval x t) * (1 - cv_eval y t) := by linarith
    constructor
    · exact div_pos hm0 hden
    · rw [div_lt_one hden]; linarith

theorem Q_pos (H : SeriesParallelTree) (t : ℝ) (h0 : 0 < t) (h1 : t < 1) : 0 < cvQ H t := by
  unfold cvQ
  obtain ⟨hF0, hF1⟩ := pos_lt_one H t h0 h1
  have ha : 0 < cv_eval H t / (1 - cv_eval H t) := div_pos hF0 (by linarith)
  have hb : 0 < t / (1 - t) := div_pos h0 (by linarith)
  exact div_pos ha hb

theorem Q_leaf (t : ℝ) (h0 : 0 < t) (h1 : t < 1) : cvQ SeriesParallelTree.leaf t = 1 := by
  unfold cvQ
  simp only [cv_eval]
  have hx : t / (1 - t) ≠ 0 := div_ne_zero (ne_of_gt h0) (by linarith)
  exact div_self hx

theorem Q_series (A B : SeriesParallelTree) (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    cvQ (SeriesParallelTree.series A B) t =
      1/(1/(cvQ A t * cvQ B t * (t/(1-t))) + 1/(cvQ A t) + 1/(cvQ B t)) := by
  obtain ⟨hA0, hA1⟩ := pos_lt_one A t h0 h1
  obtain ⟨hB0, hB1⟩ := pos_lt_one B t h0 h1
  unfold cvQ at *
  simp only [cv_eval]
  have ht : t ≠ 0 := ne_of_gt h0
  have ht1 : 1 - t ≠ 0 := by linarith
  have hA : cv_eval A t ≠ 0 := ne_of_gt hA0
  have hA1' : 1 - cv_eval A t ≠ 0 := by linarith
  have hB : cv_eval B t ≠ 0 := ne_of_gt hB0
  have hB1' : 1 - cv_eval B t ≠ 0 := by linarith
  have hAB : 1 - cv_eval A t * cv_eval B t ≠ 0 := by nlinarith [hA0,hA1,hB0,hB1]
  field_simp
  rw [show (1 - cv_eval A t)*(1 - cv_eval B t + cv_eval B t) + cv_eval A t*(1-cv_eval B t)
        = 1 - cv_eval A t * cv_eval B t by ring, div_self hAB]

theorem parallel_identity (a b X : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (hX : 0 < X) :
    max ((a/(1-a))/X) ((b/(1-b))/X) + ((a/(1-a))/X)*((b/(1-b))/X)*X
      = (cv_parallel a b / (1 - cv_parallel a b)) / X := by
  have ha1' : 1 - a ≠ 0 := by linarith
  have hb1' : 1 - b ≠ 0 := by linarith
  have hX' : X ≠ 0 := ne_of_gt hX
  have hC : (0:ℝ) < (1-a)*(1-b) := mul_pos (by linarith) (by linarith)
  rcases le_total a b with h | h
  · have hQ : (a/(1-a))/X ≤ (b/(1-b))/X := by
      rw [div_le_div_iff_of_pos_right hX]
      rw [div_le_div_iff₀ (by linarith : (0:ℝ) < 1-a) (by linarith : (0:ℝ) < 1-b)]
      linarith
    rw [max_eq_right hQ]
    have hcore1 : (b/(1-b))/X + ((a/(1-a))/X)*((b/(1-b))/X)*X
        = (b/(1-b) + (a/(1-a))*(b/(1-b)))/X := by
      field_simp; try ring
    have hcore2 : (cv_parallel a b / (1 - cv_parallel a b)) = b/((1-a)*(1-b)) := by
      have hbC : b + (1-a)*(1-b) ≠ 0 := by positivity
      have h1 : cv_parallel a b = b/(b + (1-a)*(1-b)) := by
        unfold cv_parallel; rw [max_eq_right h]
      have h2 : 1 - b/(b+(1-a)*(1-b)) = ((1-a)*(1-b))/(b+(1-a)*(1-b)) := by
        field_simp; try ring
      rw [h1, h2]
      field_simp; try ring
    have hcore3 : b/(1-b) + (a/(1-a))*(b/(1-b)) = b/((1-a)*(1-b)) := by
      field_simp; try ring
    rw [hcore1, hcore2, hcore3]
  · have hQ : (b/(1-b))/X ≤ (a/(1-a))/X := by
      rw [div_le_div_iff_of_pos_right hX]
      rw [div_le_div_iff₀ (by linarith : (0:ℝ) < 1-b) (by linarith : (0:ℝ) < 1-a)]
      linarith
    rw [max_eq_left hQ]
    have hcore1 : (a/(1-a))/X + ((a/(1-a))/X)*((b/(1-b))/X)*X
        = (a/(1-a) + (a/(1-a))*(b/(1-b)))/X := by
      field_simp; try ring
    have hcore2 : (cv_parallel a b / (1 - cv_parallel a b)) = a/((1-a)*(1-b)) := by
      have haC : a + (1-a)*(1-b) ≠ 0 := by positivity
      have h1 : cv_parallel a b = a/(a + (1-a)*(1-b)) := by
        unfold cv_parallel; rw [max_eq_left h]
      have h2 : 1 - a/(a+(1-a)*(1-b)) = ((1-a)*(1-b))/(a+(1-a)*(1-b)) := by
        field_simp; try ring
      rw [h1, h2]
      field_simp; try ring
    have hcore3 : a/(1-a) + (a/(1-a))*(b/(1-b)) = a/((1-a)*(1-b)) := by
      field_simp; try ring
    rw [hcore1, hcore2, hcore3]

theorem Q_parallel (A B : SeriesParallelTree) (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    cvQ (SeriesParallelTree.parallel A B) t =
      max (cvQ A t) (cvQ B t) + cvQ A t * cvQ B t * (t/(1-t)) := by
  obtain ⟨hA0, hA1⟩ := pos_lt_one A t h0 h1
  obtain ⟨hB0, hB1⟩ := pos_lt_one B t h0 h1
  unfold cvQ at *
  simp only [cv_eval]
  have hX : 0 < t/(1-t) := by positivity
  exact (parallel_identity (cv_eval A t) (cv_eval B t) (t/(1-t)) hA0 hA1 hB0 hB1 hX).symm

theorem Q_series_strict (A B : SeriesParallelTree)
    (hA : ∀ t1 t2, 0 < t1 → t1 < t2 → t2 < 1 → cvQ A t1 ≤ cvQ A t2)
    (hB : ∀ t1 t2, 0 < t1 → t1 < t2 → t2 < 1 → cvQ B t1 ≤ cvQ B t2)
    (t1 t2 : ℝ) (h0 : 0 < t1) (h12 : t1 < t2) (h2lt : t2 < 1) :
    cvQ (SeriesParallelTree.series A B) t1 < cvQ (SeriesParallelTree.series A B) t2 := by
  have h0' : 0 < t2 := lt_trans h0 h12
  have h1lt : t1 < 1 := lt_trans h12 h2lt
  rw [Q_series A B t1 h0 h1lt, Q_series A B t2 h0' h2lt]
  have hX1 : 0 < t1/(1-t1) := by positivity
  have hX2 : 0 < t2/(1-t2) := by positivity
  have hXlt : t1/(1-t1) < t2/(1-t2) := by
    have h1 : (0:ℝ) < 1 - t1 := by linarith
    have h2 : (0:ℝ) < 1 - t2 := by linarith
    rw [div_lt_div_iff₀ h1 h2]; nlinarith
  have hQA1 := Q_pos A t1 h0 h1lt
  have hQA2 := Q_pos A t2 h0' h2lt
  have hQB1 := Q_pos B t1 h0 h1lt
  have hQB2 := Q_pos B t2 h0' h2lt
  have hQAlt := hA t1 t2 h0 h12 h2lt
  have hQBlt := hB t1 t2 h0 h12 h2lt
  have hP1 : 0 < cvQ A t1 * cvQ B t1 * (t1/(1-t1)) := by positivity
  have hPlt : cvQ A t1 * cvQ B t1 * (t1/(1-t1)) < cvQ A t2 * cvQ B t2 * (t2/(1-t2)) := by
    have hPab_le : cvQ A t1 * cvQ B t1 ≤ cvQ A t2 * cvQ B t2 :=
      mul_le_mul hQAlt hQBlt (le_of_lt hQB1) (le_of_lt hQA2)
    have hPab1pos : 0 < cvQ A t1 * cvQ B t1 := mul_pos hQA1 hQB1
    have step1 : cvQ A t1 * cvQ B t1 * (t1/(1-t1)) < cvQ A t1 * cvQ B t1 * (t2/(1-t2)) :=
      mul_lt_mul_of_pos_left hXlt hPab1pos
    have step2 : cvQ A t1 * cvQ B t1 * (t2/(1-t2)) ≤ cvQ A t2 * cvQ B t2 * (t2/(1-t2)) :=
      mul_le_mul_of_nonneg_right hPab_le (le_of_lt hX2)
    exact lt_of_lt_of_le step1 step2
  have hterm1 : 1/(cvQ A t2 * cvQ B t2 * (t2/(1-t2))) < 1/(cvQ A t1 * cvQ B t1 * (t1/(1-t1))) :=
    one_div_lt_one_div_of_lt hP1 hPlt
  have hterm2 : 1/(cvQ A t2) ≤ 1/(cvQ A t1) := one_div_le_one_div_of_le hQA1 hQAlt
  have hterm3 : 1/(cvQ B t2) ≤ 1/(cvQ B t1) := one_div_le_one_div_of_le hQB1 hQBlt
  have hG2pos : 0 < 1/(cvQ A t2 * cvQ B t2 * (t2/(1-t2))) + 1/(cvQ A t2) + 1/(cvQ B t2) := by positivity
  have hGlt : 1/(cvQ A t2 * cvQ B t2 * (t2/(1-t2))) + 1/(cvQ A t2) + 1/(cvQ B t2)
      < 1/(cvQ A t1 * cvQ B t1 * (t1/(1-t1))) + 1/(cvQ A t1) + 1/(cvQ B t1) := by
    linarith
  exact one_div_lt_one_div_of_lt hG2pos hGlt

theorem Q_parallel_strict (A B : SeriesParallelTree)
    (hA : ∀ t1 t2, 0 < t1 → t1 < t2 → t2 < 1 → cvQ A t1 ≤ cvQ A t2)
    (hB : ∀ t1 t2, 0 < t1 → t1 < t2 → t2 < 1 → cvQ B t1 ≤ cvQ B t2)
    (t1 t2 : ℝ) (h0 : 0 < t1) (h12 : t1 < t2) (h2lt : t2 < 1) :
    cvQ (SeriesParallelTree.parallel A B) t1 < cvQ (SeriesParallelTree.parallel A B) t2 := by
  have h0' : 0 < t2 := lt_trans h0 h12
  have h1lt : t1 < 1 := lt_trans h12 h2lt
  rw [Q_parallel A B t1 h0 h1lt, Q_parallel A B t2 h0' h2lt]
  have hX2 : 0 < t2/(1-t2) := by positivity
  have hXlt : t1/(1-t1) < t2/(1-t2) := by
    have h1 : (0:ℝ) < 1 - t1 := by linarith
    have h2 : (0:ℝ) < 1 - t2 := by linarith
    rw [div_lt_div_iff₀ h1 h2]; nlinarith
  have hQA1 := Q_pos A t1 h0 h1lt
  have hQA2 := Q_pos A t2 h0' h2lt
  have hQB1 := Q_pos B t1 h0 h1lt
  have hQB2 := Q_pos B t2 h0' h2lt
  have hQAlt := hA t1 t2 h0 h12 h2lt
  have hQBlt := hB t1 t2 h0 h12 h2lt
  have hmax : max (cvQ A t1) (cvQ B t1) ≤ max (cvQ A t2) (cvQ B t2) :=
    max_le (le_trans (le_max_left _ _) (max_le_max hQAlt (le_refl _)))
      (le_trans (le_max_right _ _) (max_le_max (le_refl _) hQBlt))
  have hPlt : cvQ A t1 * cvQ B t1 * (t1/(1-t1)) < cvQ A t2 * cvQ B t2 * (t2/(1-t2)) := by
    have hPab_le : cvQ A t1 * cvQ B t1 ≤ cvQ A t2 * cvQ B t2 :=
      mul_le_mul hQAlt hQBlt (le_of_lt hQB1) (le_of_lt hQA2)
    have hPab1pos : 0 < cvQ A t1 * cvQ B t1 := mul_pos hQA1 hQB1
    have step1 : cvQ A t1 * cvQ B t1 * (t1/(1-t1)) < cvQ A t1 * cvQ B t1 * (t2/(1-t2)) :=
      mul_lt_mul_of_pos_left hXlt hPab1pos
    have step2 : cvQ A t1 * cvQ B t1 * (t2/(1-t2)) ≤ cvQ A t2 * cvQ B t2 * (t2/(1-t2)) :=
      mul_le_mul_of_nonneg_right hPab_le (le_of_lt hX2)
    exact lt_of_lt_of_le step1 step2
  linarith

theorem Q_weak_mono (H : SeriesParallelTree) :
    ∀ t1 t2, 0 < t1 → t1 < t2 → t2 < 1 → cvQ H t1 ≤ cvQ H t2 := by
  induction H with
  | leaf =>
    intro t1 t2 h0 h12 h2
    rw [Q_leaf t1 h0 (lt_trans h12 h2), Q_leaf t2 (lt_trans h0 h12) h2]
  | series x y ihx ihy =>
    intro t1 t2 h0 h12 h2
    exact le_of_lt (Q_series_strict x y ihx ihy t1 t2 h0 h12 h2)
  | parallel x y ihx ihy =>
    intro t1 t2 h0 h12 h2
    exact le_of_lt (Q_parallel_strict x y ihx ihy t1 t2 h0 h12 h2)

theorem Q_strict_of_notleaf (H : SeriesParallelTree) (hne : H ≠ SeriesParallelTree.leaf) :
    ∀ t1 t2, 0 < t1 → t1 < t2 → t2 < 1 → cvQ H t1 < cvQ H t2 := by
  cases H with
  | leaf => exact absurd rfl hne
  | series a b =>
    intro t1 t2 h0 h12 h2
    exact Q_series_strict a b (Q_weak_mono a) (Q_weak_mono b) t1 t2 h0 h12 h2
  | parallel a b =>
    intro t1 t2 h0 h12 h2
    exact Q_parallel_strict a b (Q_weak_mono a) (Q_weak_mono b) t1 t2 h0 h12 h2

theorem Q_of_fixed (H : SeriesParallelTree) (t : ℝ) (h0 : 0 < t) (h1 : t < 1)
    (hfix : cv_eval H t = t) : cvQ H t = 1 := by
  unfold cvQ
  rw [hfix]
  have hx : t/(1-t) ≠ 0 := div_ne_zero (ne_of_gt h0) (by linarith)
  exact div_self hx

theorem Q_lt_one_iff (H : SeriesParallelTree) (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    cvQ H t < 1 ↔ cv_eval H t < t := by
  obtain ⟨hF0, hF1⟩ := pos_lt_one H t h0 h1
  unfold cvQ
  have ht : t ≠ 0 := ne_of_gt h0
  have ht1 : 1 - t ≠ 0 := by linarith
  have hF : 1 - cv_eval H t ≠ 0 := by linarith
  rw [div_lt_one (by positivity : (0:ℝ) < t/(1-t))]
  rw [div_lt_div_iff₀ (by linarith : (0:ℝ) < 1 - cv_eval H t) (by linarith : (0:ℝ) < 1 - t)]
  constructor <;> intro h <;> nlinarith

theorem one_lt_Q_iff (H : SeriesParallelTree) (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    1 < cvQ H t ↔ t < cv_eval H t := by
  obtain ⟨hF0, hF1⟩ := pos_lt_one H t h0 h1
  unfold cvQ
  have ht : t ≠ 0 := ne_of_gt h0
  have ht1 : 1 - t ≠ 0 := by linarith
  have hF : 1 - cv_eval H t ≠ 0 := by linarith
  rw [one_lt_div (by positivity : (0:ℝ) < t/(1-t))]
  rw [div_lt_div_iff₀ (by linarith : (0:ℝ) < 1 - t) (by linarith : (0:ℝ) < 1 - cv_eval H t)]
  constructor <;> intro h <;> nlinarith

end cv_negativity_hierarchical_unique_transition_sp_motifs

/-- Every qualifying series-parallel tree has a unique interior fixed point with a sharp single-crossing transition. -/
theorem cv_negativity_hierarchical_unique_transition_sp_motifs
    (H : SeriesParallelTree)
    (hpath : 2 ≤ sp_tree_min_path_len H)
    (hcut : 2 ≤ sp_tree_min_cut_size H) :
    ∃ t_H : ℝ, 0 < t_H ∧ t_H < 1 ∧ cv_eval H t_H = t_H ∧
      (∀ t : ℝ, 0 < t → t < t_H → cv_eval H t < t) ∧
      (∀ t : ℝ, t_H < t → t < 1 → t < cv_eval H t) := by
  obtain ⟨tH, ht0, ht1, hfix⟩ := cv_negativity_interior_fixed_point_exists H hpath hcut
  have hne : H ≠ SeriesParallelTree.leaf := by
    intro h; subst h; simp [sp_tree_min_path_len] at hpath
  have hstrict := cv_negativity_hierarchical_unique_transition_sp_motifs.Q_strict_of_notleaf H hne
  have hQtH : cv_negativity_hierarchical_unique_transition_sp_motifs.cvQ H tH = 1 :=
    cv_negativity_hierarchical_unique_transition_sp_motifs.Q_of_fixed H tH ht0 ht1 hfix
  refine ⟨tH, ht0, ht1, hfix, ?_, ?_⟩
  · intro t h0 httH
    have hlt : cv_negativity_hierarchical_unique_transition_sp_motifs.cvQ H t <
        cv_negativity_hierarchical_unique_transition_sp_motifs.cvQ H tH := hstrict t tH h0 httH ht1
    rw [hQtH] at hlt
    exact (cv_negativity_hierarchical_unique_transition_sp_motifs.Q_lt_one_iff H t h0 (lt_trans httH ht1)).mp hlt
  · intro t htHt h1
    have hlt : cv_negativity_hierarchical_unique_transition_sp_motifs.cvQ H tH <
        cv_negativity_hierarchical_unique_transition_sp_motifs.cvQ H t := hstrict tH t ht0 htHt h1
    rw [hQtH] at hlt
    exact (cv_negativity_hierarchical_unique_transition_sp_motifs.one_lt_Q_iff H t (lt_trans ht0 htHt) h1).mp hlt

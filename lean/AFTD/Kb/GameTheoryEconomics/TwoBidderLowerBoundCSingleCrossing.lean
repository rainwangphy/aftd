import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsCSingleCrossing
import AFTD.Kb.GameTheoryEconomics.IsSubmodularOverSignals
import AFTD.Kb.GameTheoryEconomics.IsExPostTie
import AFTD.Kb.GameTheoryEconomics.IsFeasibleAllocationRule
import AFTD.Kb.GameTheoryEconomics.IsWelfareAlphaApproximation
import AFTD.Kb.GameTheoryEconomics.TieMonotonicity
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# two_bidder_lower_bound_c_single_crossing

Topic: mechanism_design   Node: fa24cd7af280

Provenance: formalization of a published result. Source: arXiv:2612.01633 Proposition 7.5

For every c ≥ 1 and every ε > 0, there exists a valuation profile v : Fin 2 → (Fin 2 → Fin 2) → ℝ for two bidders with binary signals (Fin 2 → Fin 2) satisfying nonnegativity, coordinate monotonicity, submodularity over signals, and c-single crossing, such that for every feasible allocation rule alloc and payment rule pay that is ex-post truthful in expectation for v, any social welfare approximation factor α for v satisfies 2 - 1 / c - ε ≤ α.
-/

def two_bidder_lower_bound_c_single_crossing_v (H c : ℝ) (i : Fin 2) (s : Fin 2 → Fin 2) : ℝ :=
  if i = 0 then 1 + H * (s 0 : ℝ) else c * H * (s 0 : ℝ)

lemma two_bidder_lower_bound_c_single_crossing_update_zero (s : Fin 2 → Fin 2) (i : Fin 2) (x : Fin 2) :
    Function.update s i x 0 = if i = 0 then x else s 0 := by
  by_cases hi : i = 0
  · subst hi; rw [Function.update_self, if_pos rfl]
  · rw [Function.update_of_ne (Ne.symm hi), if_neg hi]

lemma two_bidder_lower_bound_c_single_crossing_nonneg (H c : ℝ) (hH : 0 ≤ H) (hc : 1 ≤ c) (i : Fin 2) (s : Fin 2 → Fin 2) :
    0 ≤ two_bidder_lower_bound_c_single_crossing_v H c i s := by
  dsimp [two_bidder_lower_bound_c_single_crossing_v]
  split_ifs <;> positivity

lemma two_bidder_lower_bound_c_single_crossing_monotone (H c : ℝ) (hH : 0 ≤ H) (hc : 1 ≤ c) (i : Fin 2) :
    Monotone (two_bidder_lower_bound_c_single_crossing_v H c i) := by
  intro s t hst
  have hs0 : (s 0 : ℝ) ≤ (t 0 : ℝ) := by
    have := hst 0
    exact Nat.cast_le.mpr (Fin.le_iff_val_le_val.mp this)
  dsimp [two_bidder_lower_bound_c_single_crossing_v]
  split_ifs <;> gcongr

lemma two_bidder_lower_bound_c_single_crossing_submodular (H c : ℝ) :
    IsSubmodularOverSignals (fun _ => Fin 2) (two_bidder_lower_bound_c_single_crossing_v H c) := by
  intro j i u z ai bi huz hab
  dsimp [two_bidder_lower_bound_c_single_crossing_v]
  rw [two_bidder_lower_bound_c_single_crossing_update_zero z i bi,
      two_bidder_lower_bound_c_single_crossing_update_zero z i ai,
      two_bidder_lower_bound_c_single_crossing_update_zero u i bi,
      two_bidder_lower_bound_c_single_crossing_update_zero u i ai]
  split_ifs <;> ring_nf <;> linarith

lemma two_bidder_lower_bound_c_single_crossing_single_crossing (H c : ℝ) (hH : 0 ≤ H) (hc : 1 ≤ c) :
    IsCSingleCrossing (fun _ => Fin 2) c (two_bidder_lower_bound_c_single_crossing_v H c) := by
  intro i j s ai bi hab
  have hab_le : (ai : ℝ) ≤ (bi : ℝ) := Nat.cast_le.mpr (Fin.le_iff_val_le_val.mp hab)
  have hc1 : 0 ≤ c - 1 := sub_nonneg.mpr hc
  have hdiff : 0 ≤ (bi : ℝ) - (ai : ℝ) := sub_nonneg.mpr hab_le
  have hHdiff : 0 ≤ H * ((bi : ℝ) - (ai : ℝ)) := mul_nonneg hH hdiff
  dsimp [two_bidder_lower_bound_c_single_crossing_v]
  rw [two_bidder_lower_bound_c_single_crossing_update_zero s i bi,
      two_bidder_lower_bound_c_single_crossing_update_zero s i ai]
  split_ifs <;> (try linarith)
  · have : (1 + H * (bi : ℝ)) - (1 + H * (ai : ℝ)) ≤ c * ((1 + H * (bi : ℝ)) - (1 + H * (ai : ℝ))) := by
      calc
        (1 + H * (bi : ℝ)) - (1 + H * (ai : ℝ)) = 1 * (H * ((bi : ℝ) - (ai : ℝ))) := by ring
        _ ≤ c * (H * ((bi : ℝ) - (ai : ℝ))) := by nlinarith
        _ = c * ((1 + H * (bi : ℝ)) - (1 + H * (ai : ℝ))) := by ring
    linarith

/-- Two-bidder lower bound for truthful-in-expectation mechanisms under c-single crossing -/
theorem two_bidder_lower_bound_c_single_crossing (c : ℝ) (hc : 1 ≤ c) (ε : ℝ) (hε : 0 < ε) :
    ∃ (v : Fin 2 → (Fin 2 → Fin 2) → ℝ),
      (∀ i s, 0 ≤ v i s) ∧
      (∀ i, Monotone (v i)) ∧
      IsSubmodularOverSignals (fun _ => Fin 2) v ∧
      IsCSingleCrossing (fun _ => Fin 2) c v ∧
      ∀ (alloc pay : Fin 2 → (Fin 2 → Fin 2) → ℝ),
        is_feasible_allocation_rule alloc →
        is_ex_post_tie alloc pay v →
        ∀ (α : ℝ), is_welfare_alpha_approximation alloc v α →
          2 - 1 / c - ε ≤ α := by
  let s0 : Fin 2 → Fin 2 := fun _ => 0
  let s1 : Fin 2 → Fin 2 := Function.update s0 0 1
  by_cases hc1 : c = 1
  · subst hc1
    refine ⟨two_bidder_lower_bound_c_single_crossing_v 1 1,
      two_bidder_lower_bound_c_single_crossing_nonneg 1 1 (by norm_num) (by norm_num),
      two_bidder_lower_bound_c_single_crossing_monotone 1 1 (by norm_num) (by norm_num),
      two_bidder_lower_bound_c_single_crossing_submodular 1 1,
      two_bidder_lower_bound_c_single_crossing_single_crossing 1 1 (by norm_num) (by norm_num), ?_⟩
    intro alloc pay h_feas h_tie α h_approx
    have h_app0 := h_approx s0 0
    rw [Fin.sum_univ_two] at h_app0
    have hv0 : two_bidder_lower_bound_c_single_crossing_v 1 1 0 s0 = 1 := by
      dsimp [two_bidder_lower_bound_c_single_crossing_v, s0]; simp
    have hv1 : two_bidder_lower_bound_c_single_crossing_v 1 1 1 s0 = 0 := by
      dsimp [two_bidder_lower_bound_c_single_crossing_v, s0]; simp
    rw [hv0, hv1] at h_app0
    ring_nf at h_app0
    have h_feas0 : alloc 0 s0 ≤ 1 := by
      have h := h_feas.2 s0
      rw [Fin.sum_univ_two] at h
      have : 0 ≤ alloc 1 s0 := h_feas.1 1 s0
      linarith
    have h1 : 1 ≤ α := by
      have hα_pos : 0 < α := by
        by_contra h
        have : α * alloc 0 s0 ≤ 0 := by
          have : 0 ≤ alloc 0 s0 := h_feas.1 0 s0
          nlinarith
        linarith
      calc 1 ≤ α * alloc 0 s0 := h_app0
        _ ≤ α * 1 := by nlinarith
        _ = α := mul_one α
    linarith
  · have hc_gt : 1 < c := lt_of_le_of_ne hc (Ne.symm hc1)
    have hc_sub_pos : 0 < c - 1 := sub_pos.mpr hc_gt
    set H := max (1 / (c - 1)) (1 / ε) + 1 with hH_def
    have hH1 : 0 < 1 / (c - 1) := one_div_pos.mpr hc_sub_pos
    have hH2 : 0 < 1 / ε := one_div_pos.mpr hε
    have hH_pos : 0 < H := by
      dsimp [H]
      have : 0 ≤ max (1 / (c - 1)) (1 / ε) := le_trans (le_of_lt hH1) (le_max_left _ _)
      linarith
    have hH_bound1 : (c - 1) * H - 1 ≥ 0 := by
      have : 1 / (c - 1) ≤ H := le_trans (le_max_left _ _) (by linarith)
      have hmul : (c - 1) * (1 / (c - 1)) ≤ (c - 1) * H :=
        mul_le_mul_of_nonneg_left this (le_of_lt hc_sub_pos)
      rw [mul_one_div_cancel (ne_of_gt hc_sub_pos)] at hmul
      linarith
    have hH_bound2 : 1 / (c * H) ≤ ε := by
      have hc_pos : 0 < c := by linarith
      have hcH : 1 / ε ≤ c * H := by
        have : 1 / ε ≤ H := le_trans (le_max_right _ _) (by linarith)
        calc 1 / ε ≤ 1 * H := by nlinarith
          _ ≤ c * H := by nlinarith
      have hcH_pos : 0 < c * H := mul_pos hc_pos hH_pos
      rw [one_div_le hcH_pos hε]
      exact hcH
    refine ⟨two_bidder_lower_bound_c_single_crossing_v H c,
      two_bidder_lower_bound_c_single_crossing_nonneg H c (le_of_lt hH_pos) hc,
      two_bidder_lower_bound_c_single_crossing_monotone H c (le_of_lt hH_pos) hc,
      two_bidder_lower_bound_c_single_crossing_submodular H c,
      two_bidder_lower_bound_c_single_crossing_single_crossing H c (le_of_lt hH_pos) hc, ?_⟩
    intro alloc pay h_feas h_tie α h_approx
    have h_mono : alloc 0 s0 ≤ alloc 0 s1 := by
      have h := tie_monotonicity h_tie 0 s0 1
      have hv1 : two_bidder_lower_bound_c_single_crossing_v H c 0 s1 = 1 + H := by
        dsimp [two_bidder_lower_bound_c_single_crossing_v, s1]
        rw [Function.update_self]; simp
      have hv0 : two_bidder_lower_bound_c_single_crossing_v H c 0 s0 = 1 := by
        dsimp [two_bidder_lower_bound_c_single_crossing_v, s0]; simp
      have h_upd_s0 : Function.update s0 0 1 = s1 := rfl
      rw [h_upd_s0, hv1, hv0] at h
      have : 1 + H - 1 = H := by ring
      rw [this] at h
      have : 0 ≤ alloc 0 s1 - alloc 0 s0 := nonneg_of_mul_nonneg_right h hH_pos
      linarith
    have h_approx0 : 1 ≤ α * alloc 0 s0 := by
      have h := h_approx s0 0
      rw [Fin.sum_univ_two] at h
      have hv0 : two_bidder_lower_bound_c_single_crossing_v H c 0 s0 = 1 := by
        dsimp [two_bidder_lower_bound_c_single_crossing_v, s0]; simp
      have hv1 : two_bidder_lower_bound_c_single_crossing_v H c 1 s0 = 0 := by
        dsimp [two_bidder_lower_bound_c_single_crossing_v, s0]; simp
      rw [hv0, hv1] at h
      ring_nf at h
      exact h
    have h_approx1 : c * H ≤ α * (alloc 0 s1 * (1 + H) + alloc 1 s1 * (c * H)) := by
      have h := h_approx s1 1
      rw [Fin.sum_univ_two] at h
      have hv0 : two_bidder_lower_bound_c_single_crossing_v H c 0 s1 = 1 + H := by
        dsimp [two_bidder_lower_bound_c_single_crossing_v, s1]
        rw [Function.update_self]; simp
      have hv1 : two_bidder_lower_bound_c_single_crossing_v H c 1 s1 = c * H := by
        dsimp [two_bidder_lower_bound_c_single_crossing_v, s1]
        rw [Function.update_self]; simp
      rw [hv0, hv1] at h
      exact h
    have h_feas_s1 : alloc 0 s1 + alloc 1 s1 ≤ 1 ∧ 0 ≤ alloc 0 s1 ∧ 0 ≤ alloc 1 s1 := by
      have h := h_feas.2 s1
      rw [Fin.sum_univ_two] at h
      exact ⟨h, h_feas.1 0 s1, h_feas.1 1 s1⟩
    have hc_pos : 0 < c := by linarith
    have h_cH_pos : 0 < c * H := mul_pos hc_pos hH_pos
    have hW : alloc 0 s1 * (1 + H) + alloc 1 s1 * (c * H) ≤ c * H - alloc 0 s0 * ((c - 1) * H - 1) := by
      calc alloc 0 s1 * (1 + H) + alloc 1 s1 * (c * H)
        _ ≤ alloc 0 s1 * (1 + H) + (1 - alloc 0 s1) * (c * H) := by nlinarith
        _ = c * H - alloc 0 s1 * ((c - 1) * H - 1) := by ring
        _ ≤ c * H - alloc 0 s0 * ((c - 1) * H - 1) := by
          have : (alloc 0 s1 - alloc 0 s0) * ((c - 1) * H - 1) ≥ 0 :=
            mul_nonneg (by linarith) hH_bound1
          linarith
    have hα_pos : 0 < α := by
      by_contra h
      have : α * alloc 0 s0 ≤ 0 := by
        have : 0 ≤ alloc 0 s0 := h_feas.1 0 s0
        nlinarith
      linarith
    have h_bound : c * H ≤ α * c * H - ((c - 1) * H - 1) := by
      calc c * H
        _ ≤ α * (alloc 0 s1 * (1 + H) + alloc 1 s1 * (c * H)) := h_approx1
        _ ≤ α * (c * H - alloc 0 s0 * ((c - 1) * H - 1)) := by nlinarith
        _ = α * c * H - (α * alloc 0 s0) * ((c - 1) * H - 1) := by ring
        _ ≤ α * c * H - 1 * ((c - 1) * H - 1) := by
          have : 0 ≤ (α * alloc 0 s0 - 1) * ((c - 1) * H - 1) :=
            mul_nonneg (by linarith) hH_bound1
          linarith
        _ = α * c * H - ((c - 1) * H - 1) := by ring
    have h_le : ((c - 1) * H - 1) / (c * H) ≤ α - 1 := by
      rw [div_le_iff₀ h_cH_pos]
      linarith
    have h_id : ((c - 1) * H - 1) / (c * H) = 1 - 1 / c - 1 / (c * H) := by
      have hc_ne : c ≠ 0 := by linarith
      have hH_ne : H ≠ 0 := by linarith
      have : (c - 1) / c = 1 - 1 / c := by
        rw [sub_div, div_self hc_ne]
      calc ((c - 1) * H - 1) / (c * H)
        _ = ((c - 1) * H) / (c * H) - 1 / (c * H) := by ring
        _ = (c - 1) / c - 1 / (c * H) := by
          congr 1
          rw [mul_div_mul_right (c - 1) c hH_ne]
        _ = 1 - 1 / c - 1 / (c * H) := by rw [this]
    rw [h_id] at h_le
    linarith

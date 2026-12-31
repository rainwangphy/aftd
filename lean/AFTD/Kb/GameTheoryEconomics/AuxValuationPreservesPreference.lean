import AFTD.Prelude

/-!
# aux_valuation_preserves_preference

Topic: fair_division   Node: 5071cdd9e273

Provenance: formalization of a published result. Source: arXiv:2612.48002 Lemma 2

Let G be a finite set of goods with decidable equality, and v : G → ℝ a valuation taking values in {1, r} with r > 1. For an auxiliary price p with 1 ≤ p and p ≤ r, an auxiliary valuation w : G → ℝ defined by w(g) = if v(g) = r then p else 1, and a bundle X : Finset G: if p < r implies the number of low goods in X (goods with v(g) = 1) is strictly less than p, then for every bundle B : Finset G, if the value of X under v is at most the value of B under v then the value of X under w is at most the value of B under w, and if the value of X under v is strictly less than the value of B under v then the value of X under w is strictly less than the value of B under w.
-/

lemma aux_valuation_preserves_preference_filter_ne_r_eq_filter_eq_one {G : Type*} [DecidableEq G]
    (v : G → ℝ) (r : ℝ) (hr : 1 < r) (hv : ∀ g, v g = 1 ∨ v g = r) (S : Finset G) :
    S.filter (fun g => v g ≠ r) = S.filter (fun g => v g = 1) := by
  apply Finset.filter_congr
  intro g hg
  obtain h1 | hr' := hv g
  · simp [h1, ne_of_lt hr]
  · simp [hr', ne_of_gt hr]

lemma aux_valuation_preserves_preference_sum_v_eq {G : Type*} [DecidableEq G]
    (v : G → ℝ) (r : ℝ) (hr : 1 < r) (hv : ∀ g, v g = 1 ∨ v g = r) (S : Finset G) :
    ∑ g ∈ S, v g = (S.filter (fun g => v g = r)).card * r + (S.filter (fun g => v g = 1)).card := by
  rw [← aux_valuation_preserves_preference_filter_ne_r_eq_filter_eq_one v r hr hv S]
  rw [← Finset.sum_filter_add_sum_filter_not S (fun g => v g = r) v]
  congr 1
  · have : ∀ g ∈ S.filter (fun g => v g = r), v g = r := by
      intro g hg
      exact (Finset.mem_filter.mp hg).2
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  · have : ∀ g ∈ S.filter (fun g => ¬(v g = r)), v g = 1 := by
      intro g hg
      have hnot := (Finset.mem_filter.mp hg).2
      obtain h1 | hr' := hv g
      · exact h1
      · exact False.elim (hnot hr')
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma aux_valuation_preserves_preference_sum_w_eq {G : Type*} [DecidableEq G]
    (v : G → ℝ) (r p : ℝ) (hr : 1 < r) (hv : ∀ g, v g = 1 ∨ v g = r)
    (w : G → ℝ) (hw : ∀ g, w g = if v g = r then p else 1) (S : Finset G) :
    ∑ g ∈ S, w g = (S.filter (fun g => v g = r)).card * p + (S.filter (fun g => v g = 1)).card := by
  rw [← aux_valuation_preserves_preference_filter_ne_r_eq_filter_eq_one v r hr hv S]
  rw [← Finset.sum_filter_add_sum_filter_not S (fun g => v g = r) w]
  congr 1
  · have : ∀ g ∈ S.filter (fun g => v g = r), w g = p := by
      intro g hg
      rw [hw, if_pos (Finset.mem_filter.mp hg).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  · have : ∀ g ∈ S.filter (fun g => ¬(v g = r)), w g = 1 := by
      intro g hg
      rw [hw, if_neg (Finset.mem_filter.mp hg).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma aux_valuation_preserves_preference_w_eq_v_of_p_eq_r {G : Type*}
    (v : G → ℝ) (r : ℝ) (hr : 1 < r) (hv : ∀ g, v g = 1 ∨ v g = r)
    (w : G → ℝ) (hw : ∀ g, w g = if v g = r then r else 1) :
    w = v := by
  ext g
  rw [hw]
  obtain h1 | hr_eq := hv g
  · rw [if_neg, h1]
    intro h
    rw [h1] at h
    exact ne_of_lt hr h
  · rw [if_pos hr_eq, hr_eq]

/-- Auxiliary valuations preserve weak and strict preferences from the original bundle. -/
theorem aux_valuation_preserves_preference {G : Type*} [Fintype G] [DecidableEq G]
    (v : G → ℝ) (r p : ℝ) (hr : 1 < r) (hp1 : 1 ≤ p) (hpr : p ≤ r)
    (hv : ∀ g, v g = 1 ∨ v g = r)
    (w : G → ℝ) (hw : ∀ g, w g = if v g = r then p else 1)
    (X : Finset G)
    (h_cond2 : p < r → ((X.filter (fun g => v g = 1)).card : ℝ) < p) :
    ∀ B : Finset G,
      (∑ g ∈ X, v g ≤ ∑ g ∈ B, v g → ∑ g ∈ X, w g ≤ ∑ g ∈ B, w g) ∧
      (∑ g ∈ X, v g < ∑ g ∈ B, v g → ∑ g ∈ X, w g < ∑ g ∈ B, w g) := by
  intro B
  by_cases hpr_eq : p = r
  · have hw' : ∀ g, w g = if v g = r then r else 1 := by
      intro g
      rw [hw, hpr_eq]
    have hwv : w = v := aux_valuation_preserves_preference_w_eq_v_of_p_eq_r v r hr hv w hw'
    rw [hwv]
    exact ⟨id, id⟩
  · have hpr_lt : p < r := lt_of_le_of_ne hpr hpr_eq
    have he_lt_p : ((X.filter (fun g => v g = 1)).card : ℝ) < p := h_cond2 hpr_lt
    let u_nat := (B.filter (fun g => v g = r)).card
    let q_nat := (X.filter (fun g => v g = r)).card
    let s_nat := (B.filter (fun g => v g = 1)).card
    let e_nat := (X.filter (fun g => v g = 1)).card
    let u : ℝ := (u_nat : ℝ)
    let q : ℝ := (q_nat : ℝ)
    let s : ℝ := (s_nat : ℝ)
    let e : ℝ := (e_nat : ℝ)
    have h_vX : ∑ g ∈ X, v g = q * r + e := aux_valuation_preserves_preference_sum_v_eq v r hr hv X
    have h_vB : ∑ g ∈ B, v g = u * r + s := aux_valuation_preserves_preference_sum_v_eq v r hr hv B
    have h_wX : ∑ g ∈ X, w g = q * p + e := aux_valuation_preserves_preference_sum_w_eq v r p hr hv w hw X
    have h_wB : ∑ g ∈ B, w g = u * p + s := aux_valuation_preserves_preference_sum_w_eq v r p hr hv w hw B
    have h_id : (u * p + s) - (q * p + e) = ((u * r + s) - (q * r + e)) + (q - u) * (r - p) := by ring
    by_cases huq : u_nat ≤ q_nat
    · have huq_r : u ≤ q := Nat.cast_le.mpr huq
      have h_nonneg : 0 ≤ (q - u) * (r - p) := mul_nonneg (by linarith) (by linarith)
      constructor
      · intro h_le
        rw [h_vX, h_vB] at h_le
        rw [h_wX, h_wB]
        linarith
      · intro h_lt
        rw [h_vX, h_vB] at h_lt
        rw [h_wX, h_wB]
        linarith
    · have hlt : q_nat < u_nat := Nat.lt_of_not_ge huq
      have huq_r : 1 ≤ u - q := by
        have hle : (q_nat.succ : ℝ) ≤ (u_nat : ℝ) := Nat.cast_le.mpr hlt
        rw [Nat.cast_succ] at hle
        linarith
      have hs_nonneg : 0 ≤ s := Nat.cast_nonneg s_nat
      have h_diff_pos : 0 < (u * p + s) - (q * p + e) := by
        have hp_le : p ≤ (u - q) * p := by
          calc p = 1 * p := (one_mul p).symm
          _ ≤ (u - q) * p := mul_le_mul_of_nonneg_right huq_r (by linarith)
        linarith
      have h_w_lt : ∑ g ∈ X, w g < ∑ g ∈ B, w g := by
        rw [h_wX, h_wB]
        linarith
      constructor
      · intro _
        exact le_of_lt h_w_lt
      · intro _
        exact h_w_lt

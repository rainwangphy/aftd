import AFTD.Prelude

/-!
# polynomial_eventually_one_sided_sign

Topic: analysis   Node: 4f38900f8a9c

Provenance: helper lemma. One-sided branch selection for CV series-parallel critical windows, OP-3076

Every real polynomial has a weakly constant sign in some left neighborhood and in some right neighborhood of any real point, allowing the polynomial to vanish at the point or identically.
-/

open Filter in
theorem polynomial_eventually_one_sided_sign (p : Polynomial ℝ) (r : ℝ) :
    ((∀ᶠ x in nhdsWithin r (Set.Iic r), 0 ≤ p.eval x) ∨ (∀ᶠ x in nhdsWithin r (Set.Iic r), p.eval x ≤ 0)) ∧
    ((∀ᶠ x in nhdsWithin r (Set.Ici r), 0 ≤ p.eval x) ∨ (∀ᶠ x in nhdsWithin r (Set.Ici r), p.eval x ≤ 0)) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · set n := p.rootMultiplicity r
    set q := p /ₘ (Polynomial.X - Polynomial.C r) ^ n
    have h_fac : (Polynomial.X - Polynomial.C r) ^ n * q = p :=
      Polynomial.pow_mul_divByMonic_rootMultiplicity_eq p r
    have hq_ne : q.eval r ≠ 0 :=
      Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero r hp
    have h_eval : ∀ x, p.eval x = (x - r) ^ n * q.eval x := by
      intro x
      rw [← h_fac]
      simp
    have h_ici_pow : ∀ᶠ x in nhdsWithin r (Set.Ici r), 0 ≤ (x - r) ^ n := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact pow_nonneg (sub_nonneg.mpr hx) n
    have hq_cases := hq_ne.lt_or_gt
    rcases hq_cases with hq_neg | hq_pos
    · -- q.eval r < 0
      have hq_lt : ∀ᶠ x in nhds r, q.eval x < 0 :=
        ContinuousAt.eventually_lt q.continuousAt continuousAt_const hq_neg
      have hq_le_iic : ∀ᶠ x in nhdsWithin r (Set.Iic r), q.eval x ≤ 0 :=
        (hq_lt.filter_mono (nhdsWithin_le_nhds (s := Set.Iic r))).mono fun _ h => le_of_lt h
      have hq_le_ici : ∀ᶠ x in nhdsWithin r (Set.Ici r), q.eval x ≤ 0 :=
        (hq_lt.filter_mono (nhdsWithin_le_nhds (s := Set.Ici r))).mono fun _ h => le_of_lt h
      have h_ici : ∀ᶠ x in nhdsWithin r (Set.Ici r), p.eval x ≤ 0 := by
        filter_upwards [h_ici_pow, hq_le_ici] with x h_pow h_q
        rw [h_eval]
        exact mul_nonpos_of_nonneg_of_nonpos h_pow h_q
      rcases Nat.even_or_odd n with he | ho
      · -- Even n
        have h_iic_pow : ∀ᶠ x in nhdsWithin r (Set.Iic r), 0 ≤ (x - r) ^ n := by
          filter_upwards [self_mem_nhdsWithin] with x _
          exact Even.pow_nonneg he (x - r)
        have h_iic : ∀ᶠ x in nhdsWithin r (Set.Iic r), p.eval x ≤ 0 := by
          filter_upwards [h_iic_pow, hq_le_iic] with x h_pow h_q
          rw [h_eval]
          exact mul_nonpos_of_nonneg_of_nonpos h_pow h_q
        exact ⟨Or.inr h_iic, Or.inr h_ici⟩
      · -- Odd n
        have h_iic_pow : ∀ᶠ x in nhdsWithin r (Set.Iic r), (x - r) ^ n ≤ 0 := by
          filter_upwards [self_mem_nhdsWithin] with x hx
          exact Odd.pow_nonpos ho (sub_nonpos.mpr hx)
        have h_iic : ∀ᶠ x in nhdsWithin r (Set.Iic r), 0 ≤ p.eval x := by
          filter_upwards [h_iic_pow, hq_le_iic] with x h_pow h_q
          rw [h_eval]
          exact mul_nonneg_of_nonpos_of_nonpos h_pow h_q
        exact ⟨Or.inl h_iic, Or.inr h_ici⟩
    · -- 0 < q.eval r
      have hq_gt : ∀ᶠ x in nhds r, 0 < q.eval x :=
        ContinuousAt.eventually_lt continuousAt_const q.continuousAt hq_pos
      have hq_ge_iic : ∀ᶠ x in nhdsWithin r (Set.Iic r), 0 ≤ q.eval x :=
        (hq_gt.filter_mono (nhdsWithin_le_nhds (s := Set.Iic r))).mono fun _ h => le_of_lt h
      have hq_ge_ici : ∀ᶠ x in nhdsWithin r (Set.Ici r), 0 ≤ q.eval x :=
        (hq_gt.filter_mono (nhdsWithin_le_nhds (s := Set.Ici r))).mono fun _ h => le_of_lt h
      have h_ici : ∀ᶠ x in nhdsWithin r (Set.Ici r), 0 ≤ p.eval x := by
        filter_upwards [h_ici_pow, hq_ge_ici] with x h_pow h_q
        rw [h_eval]
        exact mul_nonneg h_pow h_q
      rcases Nat.even_or_odd n with he | ho
      · -- Even n
        have h_iic_pow : ∀ᶠ x in nhdsWithin r (Set.Iic r), 0 ≤ (x - r) ^ n := by
          filter_upwards [self_mem_nhdsWithin] with x _
          exact Even.pow_nonneg he (x - r)
        have h_iic : ∀ᶠ x in nhdsWithin r (Set.Iic r), 0 ≤ p.eval x := by
          filter_upwards [h_iic_pow, hq_ge_iic] with x h_pow h_q
          rw [h_eval]
          exact mul_nonneg h_pow h_q
        exact ⟨Or.inl h_iic, Or.inl h_ici⟩
      · -- Odd n
        have h_iic_pow : ∀ᶠ x in nhdsWithin r (Set.Iic r), (x - r) ^ n ≤ 0 := by
          filter_upwards [self_mem_nhdsWithin] with x hx
          exact Odd.pow_nonpos ho (sub_nonpos.mpr hx)
        have h_iic : ∀ᶠ x in nhdsWithin r (Set.Iic r), p.eval x ≤ 0 := by
          filter_upwards [h_iic_pow, hq_ge_iic] with x h_pow h_q
          rw [h_eval]
          exact mul_nonpos_of_nonpos_of_nonneg h_pow h_q
        exact ⟨Or.inr h_iic, Or.inl h_ici⟩

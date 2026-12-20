import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiPacketPoleSpacing
import AFTD.Kb.Tcs.BonsaiTwoPacketSeparation
import AFTD.Kb.Tcs.BonsaiPacketFraction
import AFTD.Kb.Tcs.BonsaiPacketFullTest
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiPacketDenominatorCenter
import AFTD.Kb.Tcs.BonsaiCenterPacketSeparation
import AFTD.Kb.Tcs.BonsaiTerminalPacketSeparation

/-!
# bonsai_terminal_mean_separation

Topic: combinatorics   Node: 0213f7f451c1

Provenance: helper lemma. OP-3598, arXiv:2612.18870, IN-2386. Experiments 69902, 69948, 69951 and 69974. Separation by means in place of degree gcd.

For a nonzero terminal quotient W and comparable growing natural arguments x,y with y−x tending to infinity, no second polynomial R has all its row projections at x eventually equal to those of W at y if two integer tests on W have different means of support exponents. Projection at z sends X^j to 1/(z−j).
-/

open Filter Polynomial in
theorem bonsai_terminal_mean_separation
    {n : ℕ} {A B : Fin n → Fin n → Prop} (ha : is_bonsai_ancestor_order A)
    (hb : is_bonsai_ancestor_order B) {U V : Finset (Fin n)} (size : U.card = V.card)
    (W : Polynomial (Polynomial ℤ)) (nz : W ≠ 0)
    (fac : (X - C X)*W = BonsaiLeaf.form A U - BonsaiLeaf.form B V)
    (R : Polynomial (Polynomial ℤ)) (x y : ℕ → ℕ)
    (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop)
    (C₀ : ℕ) (bound : ∀ᶠ i in atTop, y i ≤ C₀*x i)
    (sep : Tendsto (fun i => y i - x i) atTop atTop) :
    let test := fun (Z : Polynomial (Polynomial ℤ)) (c : ℕ → ℤ) =>
      ∑ i ∈ Z.support, C (c i) * Z.coeff i
    let proj := fun (P : Polynomial ℤ) (z : ℕ) => ∑ j ∈ P.support, (P.coeff j : ℚ) / ((z:ℚ) - j)
    (∃ c d, (test W c).support.card * (∑ j ∈ (test W d).support, j) ≠
      (test W d).support.card * (∑ j ∈ (test W c).support, j)) →
    (∀ c, ∀ᶠ i in atTop, proj (test R c) (x i) = proj (test W c) (y i)) → False := by
  classical
  dsimp only
  let test := fun (Z : Polynomial (Polynomial ℤ)) (c : ℕ → ℤ) =>
      ∑ i ∈ Z.support, C (c i) * Z.coeff i
  let proj := fun (P : Polynomial ℤ) (z : ℕ) =>
      ∑ j ∈ P.support, (P.coeff j : ℚ) / ((z:ℚ) - j)
  intro hmean hproj
  change (∃ c d, (test W c).support.card * (∑ j ∈ (test W d).support, j) ≠
      (test W d).support.card * (∑ j ∈ (test W c).support, j)) at hmean
  change (∀ c, ∀ᶠ i in atTop, proj (test R c) (x i) = proj (test W c) (y i)) at hproj
  obtain ⟨c0, hc0⟩ := bonsai_packet_full_test W
  let A0 : Polynomial ℤ := test W c0
  have hc0A0 : ∀ i, (W.coeff i).support ⊆ A0.support := by
    intro i
    exact hc0 i
  have hA0pos : 0 < A0.support.card := by
    have hWne : W.support.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      apply nz
      ext i
      have hcoeffzero : W.coeff i = 0 := by
        by_contra hcoeffne
        have hmem : i ∈ W.support := Polynomial.mem_support_iff.mpr hcoeffne
        rw [hne] at hmem
        simp at hmem
      simp [hcoeffzero]
    obtain ⟨i, hi⟩ := hWne
    have hcoeffne : W.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
    have hsupp_ne : (W.coeff i).support.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      apply hcoeffne
      ext j
      rw [Polynomial.coeff_zero]
      by_contra hj
      have hmem : j ∈ (W.coeff i).support := Polynomial.mem_support_iff.mpr hj
      rw [hne] at hmem
      simp at hmem
    obtain ⟨j, hj⟩ := hsupp_ne
    have hjA0 : j ∈ A0.support := hc0A0 i hj
    exact Finset.card_pos.mpr ⟨j, hjA0⟩
  obtain ⟨c, d, hmean_cd⟩ := hmean
  have hCcpos : 0 < (test W c).support.card := by
    apply Nat.pos_of_ne_zero
    intro hzero
    have hempty : (test W c).support = ∅ := Finset.card_eq_zero.mp hzero
    have hSc0 : (∑ j ∈ (test W c).support, j) = 0 := by simp [hempty]
    apply hmean_cd
    simp [hzero, hSc0]
  have hCdpos : 0 < (test W d).support.card := by
    apply Nat.pos_of_ne_zero
    intro hzero
    have hempty : (test W d).support = ∅ := Finset.card_eq_zero.mp hzero
    have hSd0 : (∑ j ∈ (test W d).support, j) = 0 := by simp [hempty]
    apply hmean_cd
    simp [hzero, hSd0]
  have hsep_mean :
      ((test W c).support.card * (∑ j ∈ A0.support, j) ≠
        A0.support.card * (∑ j ∈ (test W c).support, j)) ∨
      ((test W d).support.card * (∑ j ∈ A0.support, j) ≠
        A0.support.card * (∑ j ∈ (test W d).support, j)) := by
    by_cases h1 : (test W c).support.card * (∑ j ∈ A0.support, j) ≠
        A0.support.card * (∑ j ∈ (test W c).support, j)
    · exact Or.inl h1
    · right
      have hceq : (test W c).support.card * (∑ j ∈ A0.support, j) =
          A0.support.card * (∑ j ∈ (test W c).support, j) := not_not.mp h1
      intro hdeq
      have hprod : A0.support.card *
          ((test W c).support.card * (∑ j ∈ (test W d).support, j)) =
          A0.support.card *
          ((test W d).support.card * (∑ j ∈ (test W c).support, j)) := by
        calc
          A0.support.card * ((test W c).support.card * (∑ j ∈ (test W d).support, j))
              = (test W c).support.card * (A0.support.card * (∑ j ∈ (test W d).support, j)) := by ring
          _ = (test W c).support.card * ((test W d).support.card * (∑ j ∈ A0.support, j)) := by rw [hdeq.symm]
          _ = (test W d).support.card * ((test W c).support.card * (∑ j ∈ A0.support, j)) := by ring
          _ = (test W d).support.card * (A0.support.card * (∑ j ∈ (test W c).support, j)) := by rw [hceq]
          _ = A0.support.card * ((test W d).support.card * (∑ j ∈ (test W c).support, j)) := by ring
      exact hmean_cd (Nat.mul_left_cancel hA0pos hprod)
  obtain ⟨e, he_mean, he_pos⟩ : ∃ e : ℕ → ℤ,
      (test W e).support.card * (∑ j ∈ A0.support, j) ≠
        A0.support.card * (∑ j ∈ (test W e).support, j) ∧
      0 < (test W e).support.card := by
    rcases hsep_mean with h | h
    · exact ⟨c, h, hCcpos⟩
    · exact ⟨d, h, hCdpos⟩
  let Ae : Polynomial ℤ := test W e
  have he_mean_Ae : Ae.support.card * (∑ j ∈ A0.support, j) ≠
      A0.support.card * (∑ j ∈ Ae.support, j) := he_mean
  have hAepos : 0 < Ae.support.card := he_pos
  have hx_eval (P : Polynomial ℤ) : ∀ᶠ i in atTop,
      proj P (x i) =
        Polynomial.eval (x i : ℚ) (bonsai_packet_fraction_P P) /
        Polynomial.eval (x i : ℚ) (bonsai_packet_fraction_Q P) := by
    have hxbig : ∀ᶠ i in atTop, P.natDegree < x i :=
      hx (Filter.eventually_gt_atTop P.natDegree)
    filter_upwards [hxbig] with i hi
    dsimp only [proj]
    have hne : ∀ j ∈ P.support, (x i : ℚ) ≠ (j : ℚ) := by
      intro j hj
      have hjle : j ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp j hj
      have hlt : j < x i := lt_of_le_of_lt hjle hi
      have hltq : (j : ℚ) < (x i : ℚ) := by exact_mod_cast hlt
      exact ne_of_gt hltq
    exact (bonsai_packet_fraction_eval_P_div_Q P (x i : ℚ) hne).symm
  have hy_eval (P : Polynomial ℤ) : ∀ᶠ i in atTop,
      proj P (y i) =
        Polynomial.eval (y i : ℚ) (bonsai_packet_fraction_P P) /
        Polynomial.eval (y i : ℚ) (bonsai_packet_fraction_Q P) := by
    have hybig : ∀ᶠ i in atTop, P.natDegree < y i :=
      hy (Filter.eventually_gt_atTop P.natDegree)
    filter_upwards [hybig] with i hi
    dsimp only [proj]
    have hne : ∀ j ∈ P.support, (y i : ℚ) ≠ (j : ℚ) := by
      intro j hj
      have hjle : j ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp j hj
      have hlt : j < y i := lt_of_le_of_lt hjle hi
      have hltq : (j : ℚ) < (y i : ℚ) := by exact_mod_cast hlt
      exact ne_of_gt hltq
    exact (bonsai_packet_fraction_eval_P_div_Q P (y i : ℚ) hne).symm
  have ratio_of (cc : ℕ → ℤ) : ∀ᶠ i in atTop,
      Polynomial.eval (x i : ℚ) (bonsai_packet_fraction_P (test R cc)) /
          Polynomial.eval (x i : ℚ) (bonsai_packet_fraction_Q (test R cc)) =
        Polynomial.eval (y i : ℚ) (bonsai_packet_fraction_P (test W cc)) /
          Polynomial.eval (y i : ℚ) (bonsai_packet_fraction_Q (test W cc)) := by
    filter_upwards [hproj cc, hx_eval (test R cc), hy_eval (test W cc)] with i hp hxr hyr
    exact hxr.symm.trans (hp.trans hyr)
  let AR0 : Polynomial ℤ := test R c0
  let ARe : Polynomial ℤ := test R e
  have hcent0 := bonsai_packet_denominator_center A0
  dsimp only at hcent0
  obtain ⟨hQ0_monic, hQ0_deg, hQ0_next, hP0_cop⟩ := hcent0
  have hcente := bonsai_packet_denominator_center Ae
  dsimp only at hcente
  obtain ⟨hQe_monic, hQe_deg, hQe_next, hPe_cop⟩ := hcente
  have hQR0ne : bonsai_packet_fraction_Q AR0 ≠ 0 :=
    bonsai_packet_fraction_Q_ne_zero AR0
  have hQRene : bonsai_packet_fraction_Q ARe ≠ 0 :=
    bonsai_packet_fraction_Q_ne_zero ARe
  have hdeg0 : 0 < (bonsai_packet_fraction_Q A0).natDegree := by
    rw [hQ0_deg]
    exact hA0pos
  have hdege : 0 < (bonsai_packet_fraction_Q Ae).natDegree := by
    rw [hQe_deg]
    exact hAepos
  have hdiff : ((bonsai_packet_fraction_Q Ae).natDegree : ℚ) *
        (bonsai_packet_fraction_Q A0).nextCoeff ≠
      ((bonsai_packet_fraction_Q A0).natDegree : ℚ) *
        (bonsai_packet_fraction_Q Ae).nextCoeff := by
    rw [hQe_deg, hQ0_deg, hQ0_next, hQe_next]
    intro h
    apply he_mean_Ae
    have hcast : (Ae.support.card : ℚ) * ((∑ j ∈ A0.support, j : ℕ) : ℚ) =
        (A0.support.card : ℚ) * ((∑ j ∈ Ae.support, j : ℕ) : ℚ) := by
      linarith
    exact_mod_cast hcast
  have hints : ∀ z : ℚ,
      Polynomial.eval z (bonsai_packet_fraction_Q AR0) = 0 →
      ∃ cc : ℤ, z = (cc : ℚ) := by
    intro z hz
    rw [bonsai_packet_fraction_eval_Q_eq_prod] at hz
    obtain ⟨j, hj, hjzero⟩ := Finset.prod_eq_zero_iff.mp hz
    refine ⟨(j : ℤ), ?_⟩
    have hzj : z = (j : ℚ) := sub_eq_zero.mp hjzero
    simpa using hzj
  have hgaps : ∀ (l : ℕ), Nat.Prime l →
      ∃ w : ℚ, ∃ dd : ℕ, ¬ l ∣ dd ∧
        Polynomial.eval w (bonsai_packet_fraction_Q A0) = 0 ∧
        Polynomial.eval w (bonsai_packet_fraction_P A0) ≠ 0 ∧
        Polynomial.eval (w + (dd : ℚ)) (bonsai_packet_fraction_Q A0) = 0 ∧
        Polynomial.eval (w + (dd : ℚ)) (bonsai_packet_fraction_P A0) ≠ 0 := by
    intro l hl
    obtain ⟨i, j, k, hjW, hkW, hmod⟩ :=
      bonsai_packet_pole_spacing ha hb size W nz fac l hl
    have hjA0 : j ∈ A0.support := hc0A0 i hjW
    have hkA0 : k ∈ A0.support := hc0A0 i hkW
    have hQj : Polynomial.eval (j : ℚ) (bonsai_packet_fraction_Q A0) = 0 := by
      rw [bonsai_packet_fraction_eval_Q_eq_prod]
      exact Finset.prod_eq_zero hjA0 (by simp)
    have hQk : Polynomial.eval (k : ℚ) (bonsai_packet_fraction_Q A0) = 0 := by
      rw [bonsai_packet_fraction_eval_Q_eq_prod]
      exact Finset.prod_eq_zero hkA0 (by simp)
    have hPj : Polynomial.eval (j : ℚ) (bonsai_packet_fraction_P A0) ≠ 0 :=
      bonsai_packet_fraction_eval_P_ne_zero A0 j hjA0
    have hPk : Polynomial.eval (k : ℚ) (bonsai_packet_fraction_P A0) ≠ 0 :=
      bonsai_packet_fraction_eval_P_ne_zero A0 k hkA0
    have hjk_ne : j ≠ k := by
      intro h
      subst h
      exact hmod rfl
    rcases lt_or_gt_of_ne hjk_ne with hlt | hgt
    · have hnotdiv : ¬ l ∣ (k - j) := by
        intro hdiv
        rcases hdiv with ⟨q, hq⟩
        have hk_eq : k = j + l * q := by
          calc k = j + (k - j) := (Nat.add_sub_of_le (le_of_lt hlt)).symm
            _ = j + l * q := by rw [hq]
        have hkmod : k % l = j % l := by
          rw [hk_eq, Nat.add_mul_mod_self_left]
        exact hmod hkmod.symm
      have hwd : (j : ℚ) + ((k - j : ℕ) : ℚ) = (k : ℚ) := by
        have hnat : j + (k - j) = k := Nat.add_sub_of_le (le_of_lt hlt)
        exact_mod_cast hnat
      refine ⟨(j : ℚ), k - j, hnotdiv, hQj, hPj, ?_, ?_⟩
      · rw [hwd]
        exact hQk
      · rw [hwd]
        exact hPk
    · have hnotdiv : ¬ l ∣ (j - k) := by
        intro hdiv
        rcases hdiv with ⟨q, hq⟩
        have hj_eq : j = k + l * q := by
          calc j = k + (j - k) := (Nat.add_sub_of_le (le_of_lt hgt)).symm
            _ = k + l * q := by rw [hq]
        have hjmod : j % l = k % l := by
          rw [hj_eq, Nat.add_mul_mod_self_left]
        exact hmod hjmod
      have hwd : (k : ℚ) + ((j - k : ℕ) : ℚ) = (j : ℚ) := by
        have hnat : k + (j - k) = j := Nat.add_sub_of_le (le_of_lt hgt)
        exact_mod_cast hnat
      refine ⟨(k : ℚ), j - k, hnotdiv, hQk, hPk, ?_, ?_⟩
      · rw [hwd]
        exact hQj
      · rw [hwd]
        exact hPj
  have hratio0 := ratio_of c0
  have hratioe := ratio_of e
  exact bonsai_center_packet_separation
    x y hx hy sep C₀ bound
    (bonsai_packet_fraction_P AR0) (bonsai_packet_fraction_Q AR0)
    (bonsai_packet_fraction_P A0) (bonsai_packet_fraction_Q A0)
    (bonsai_packet_fraction_P ARe) (bonsai_packet_fraction_Q ARe)
    (bonsai_packet_fraction_P Ae) (bonsai_packet_fraction_Q Ae)
    hQR0ne hQRene hQ0_monic hQe_monic hP0_cop hPe_cop
    hdeg0 hdege hdiff hints hgaps hratio0 hratioe

import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteQuadratureAbsoluteMomentExtremality
import AFTD.Kb.Tcs.EvenNormalQuadraturePositivePartOne
import AFTD.Kb.Tcs.NormalMomentFunctionalHermiteTest
import AFTD.Kb.Tcs.FiniteQuadratureStrictOfMoreRadii
import AFTD.Kb.Tcs.EvenNormalQuadraturePositivePart
import AFTD.Kb.Tcs.NodalQuadratureDoublesPolynomialExactness
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Monomial
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# even_normal_quadrature_positive_part_strict_antitone

Topic: online_algorithms   Node: 283e4efbd8a7

Provenance: helper lemma. step towards prior_blind_uniform_contention_four_order_plateaus

The positive-part coefficient of the order-2(r+1) standard-normal quadrature is strictly smaller than that of order 2r, for every r at least one.
-/

theorem in1545_rolle_top (f f' : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (f' x) x) (a : ℝ) (ha : f a = 0)
    (hlim : Filter.Tendsto f Filter.atTop (nhds 0)) : ∃ c, a < c ∧ f' c = 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.2 (fun x => (hd x).continuousAt)
  by_cases h : ∀ x, a < x → f x = 0
  · refine ⟨a+1, by linarith, ?_⟩
    have h0 : HasDerivAt f 0 (a+1) := by
      refine (hasDerivAt_const (a+1) (0:ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (show a < a+1 by linarith)] with x hx
      exact h x hx
    exact (hd (a+1)).unique h0
  · push Not at h
    obtain ⟨b, hab, hb⟩ := h
    have hpos : 0 < |f b|/2 := by positivity
    obtain ⟨B, hB, hbB⟩ := ((hlim.eventually (Metric.ball_mem_nhds 0 hpos)).and
      (Filter.eventually_gt_atTop b)).exists
    rw [Real.dist_eq, sub_zero] at hB
    have m1 : f b/2 ∈ Set.uIcc (f a) (f b) := by
      rw [ha, Set.mem_uIcc]
      rcases lt_or_gt_of_ne hb with h | h
      · right; constructor <;> linarith
      · left; constructor <;> linarith
    have m2 : f b/2 ∈ Set.uIcc (f b) (f B) := by
      rw [Set.mem_uIcc]
      rcases lt_or_gt_of_ne hb with h | h
      · left; rw [abs_of_neg h] at hB; have := abs_lt.1 hB; constructor <;> linarith
      · right; rw [abs_of_pos h] at hB; have := abs_lt.1 hB; constructor <;> linarith
    obtain ⟨x1, hx1, e1⟩ := intermediate_value_uIcc hc.continuousOn m1
    obtain ⟨x2, hx2, e2⟩ := intermediate_value_uIcc hc.continuousOn m2
    rw [Set.uIcc_of_le hab.le] at hx1
    rw [Set.uIcc_of_le hbB.le] at hx2
    have n1 : x1 ≠ b := by rintro rfl; apply hb; linarith
    have n0 : x1 ≠ a := by rintro rfl; apply hb; linarith
    have n2 : x2 ≠ b := by rintro rfl; apply hb; linarith
    have l1 : x1 < b := lt_of_le_of_ne hx1.2 n1
    have l0 : a < x1 := lt_of_le_of_ne hx1.1 (Ne.symm n0)
    have l2 : b < x2 := lt_of_le_of_ne hx2.1 (Ne.symm n2)
    obtain ⟨c, hcm, hc0⟩ := exists_hasDerivAt_eq_zero (f := f) (f' := f') (l1.trans l2) hc.continuousOn
      (e1.trans e2.symm) (fun x _ => hd x)
    exact ⟨c, l0.trans hcm.1, hc0⟩

theorem in1545_rolle_bot (f f' : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (f' x) x) (a : ℝ) (ha : f a = 0)
    (hlim : Filter.Tendsto f Filter.atBot (nhds 0)) : ∃ c, c < a ∧ f' c = 0 := by
  have hd' : ∀ x, HasDerivAt (fun y => f (-y)) (-(f' (-x))) x := by
    intro x
    have h := (hd (-x)).comp x (hasDerivAt_neg x)
    exact h.congr_deriv (by ring)
  obtain ⟨c, hc, h0⟩ := in1545_rolle_top (fun y => f (-y)) (fun x => -(f' (-x))) hd' (-a)
    (by simpa using ha) (hlim.comp Filter.tendsto_neg_atTop_atBot)
  exact ⟨-c, by linarith, by simpa using h0⟩

theorem in1545_rolle_count (f f' : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hlim : Filter.Tendsto f Filter.atTop (nhds 0)) (s : Finset ℝ) :
    ∀ a, f a = 0 → (∀ z ∈ s, a < z) → (∀ z ∈ s, f z = 0) →
      ∃ t : Finset ℝ, t.card = s.card + 1 ∧ ∀ c ∈ t, a < c ∧ f' c = 0 := by
  classical
  induction s using Finset.induction_on_min with
  | empty =>
    intro a ha _ _
    obtain ⟨c, hc, h0⟩ := in1545_rolle_top f f' hd a ha hlim
    exact ⟨{c}, by simp, by simpa using ⟨hc, h0⟩⟩
  | insert m s hm ih =>
    intro a ha hlt hz
    have hmz : f m = 0 := hz m (Finset.mem_insert_self _ _)
    have ham : a < m := hlt m (Finset.mem_insert_self _ _)
    obtain ⟨t, ht, hprop⟩ := ih m hmz hm (fun z hzs => hz z (Finset.mem_insert_of_mem hzs))
    have hc : Continuous f := continuous_iff_continuousAt.2 (fun x => (hd x).continuousAt)
    obtain ⟨c, hcm, hc0⟩ := exists_hasDerivAt_eq_zero (f := f) (f' := f') ham hc.continuousOn
      (ha.trans hmz.symm) (fun x _ => hd x)
    have hnot : c ∉ t := fun hct => by have := (hprop c hct).1; linarith [hcm.2]
    have hms : m ∉ s := fun h => lt_irrefl _ (hm m h)
    refine ⟨insert c t, by rw [Finset.card_insert_of_notMem hnot, ht, Finset.card_insert_of_notMem hms], ?_⟩
    intro d hd'
    rcases Finset.mem_insert.1 hd' with rfl | hdt
    · exact ⟨hcm.1, hc0⟩
    · exact ⟨ham.trans (hprop d hdt).1, (hprop d hdt).2⟩

theorem in1545_rolle_all (f f' : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (f' x) x)
    (htop : Filter.Tendsto f Filter.atTop (nhds 0)) (hbot : Filter.Tendsto f Filter.atBot (nhds 0))
    (s : Finset ℝ) (hne : s.Nonempty) (hz : ∀ z ∈ s, f z = 0) :
    ∃ t : Finset ℝ, t.card = s.card + 1 ∧ ∀ c ∈ t, f' c = 0 := by
  classical
  let m := s.min' hne
  have hm : m ∈ s := Finset.min'_mem s hne
  obtain ⟨c, hc, h0⟩ := in1545_rolle_bot f f' hd m (hz m hm) hbot
  obtain ⟨t, ht, hprop⟩ := in1545_rolle_count f f' hd htop (s.erase m) m (hz m hm)
    (fun z hzs => Finset.min'_lt_of_mem_erase_min' s hne hzs)
    (fun z hzs => hz z (Finset.mem_of_mem_erase hzs))
  have hnot : c ∉ t := fun hct => by have := (hprop c hct).1; linarith
  refine ⟨insert c t, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hnot, ht, Finset.card_erase_of_mem hm]
    have := Finset.card_pos.2 hne
    omega
  · intro d hd'
    rcases Finset.mem_insert.1 hd' with rfl | hdt
    · exact h0
    · exact (hprop d hdt).2

theorem in1545_decay (p : Polynomial ℝ) :
    Filter.Tendsto (fun x : ℝ => p.eval x * Real.exp (-x^2/2)) (Filter.cocompact ℝ) (nhds 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have := hp.add hq
    simp only [add_zero] at this
    refine this.congr (fun x => ?_)
    simp [add_mul]
  | monomial k a =>
    have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1/2) (by norm_num) (k : ℝ)
    have h2 : Filter.Tendsto (fun x : ℝ => x^k * Real.exp (-x^2/2)) (Filter.cocompact ℝ) (nhds 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine h.congr (fun x => ?_)
      simp only [Function.comp_apply]
      rw [abs_mul, abs_pow, Real.rpow_natCast, abs_of_pos (Real.exp_pos _)]
      congr 2; ring
    have h3 := h2.const_mul a
    simp only [mul_zero] at h3
    refine h3.congr (fun x => ?_)
    simp [Polynomial.eval_monomial, mul_assoc]

theorem in1545_hermite_roots (n : ℕ) :
    ∃ s : Finset ℝ, s.card = n ∧ ∀ z ∈ s, ((Polynomial.hermite n).map (Int.castRingHom ℝ)).eval z = 0 := by
  induction n with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs, hz⟩ := ih
    rcases s.eq_empty_or_nonempty with rfl | hne
    · have : n = 0 := by simpa using hs.symm
      subst this
      exact ⟨{0}, rfl, by simp⟩
    · let H : ℕ → Polynomial ℝ := fun n => (Polynomial.hermite n).map (Int.castRingHom ℝ)
      have hsucc : H (n+1) = Polynomial.X * H n - Polynomial.derivative (H n) := by
        simp only [H, Polynomial.hermite_succ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
          Polynomial.derivative_map]
      let f : ℝ → ℝ := fun x => (H n).eval x * Real.exp (-x^2/2)
      let f' : ℝ → ℝ := fun x => -((H (n+1)).eval x * Real.exp (-x^2/2))
      have hd : ∀ x, HasDerivAt f (f' x) x := by
        intro x
        have e : HasDerivAt (fun x : ℝ => Real.exp (-x^2/2)) (Real.exp (-x^2/2) * (-x)) x := by
          have h1 : HasDerivAt (fun y : ℝ => -y^2/2) (-x) x :=
            (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv (by norm_num; ring)
          exact h1.exp
        have h := ((H n).hasDerivAt x).mul e
        refine h.congr_deriv ?_
        change _ = -((H (n+1)).eval x * Real.exp (-x^2/2))
        rw [hsucc, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
        ring
      have dec := in1545_decay (H n)
      rw [cocompact_eq_atBot_atTop] at dec
      obtain ⟨t, ht, hprop⟩ := in1545_rolle_all f f' hd (dec.mono_left le_sup_right)
        (dec.mono_left le_sup_left) s hne (fun z hzs => by simp only [f]; rw [show (H n).eval z = 0 from hz z hzs, zero_mul])
      refine ⟨t, by rw [ht, hs], fun c hc => ?_⟩
      have := hprop c hc
      have h2 : (H (n+1)).eval c * Real.exp (-c^2/2) = 0 := neg_eq_zero.1 this
      exact (mul_eq_zero.1 h2).resolve_right (Real.exp_pos _).ne'

noncomputable def in1545_mom : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | (k+2) => ((k:ℝ)+1) * in1545_mom k

noncomputable def in1545_L : Polynomial ℝ →ₗ[ℝ] ℝ :=
  Polynomial.lsum (fun k => in1545_mom k • LinearMap.id)

theorem in1545_L_monomial (k : ℕ) (a : ℝ) :
    in1545_L (Polynomial.monomial k a) = in1545_mom k * a := by
  change (Polynomial.monomial k a).sum (fun n b => (in1545_mom n • LinearMap.id : ℝ →ₗ[ℝ] ℝ) b) = _
  rw [Polynomial.sum_monomial_index _ _ (by simp)]
  simp

theorem in1545_L_stein (P : Polynomial ℝ) :
    in1545_L (Polynomial.X * P) = in1545_L (Polynomial.derivative P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, Polynomial.derivative_add, map_add]
  | monomial k a =>
    rw [Polynomial.X_mul_monomial, Polynomial.derivative_monomial, in1545_L_monomial, in1545_L_monomial]
    cases k with
    | zero => simp [in1545_mom]
    | succ k => simp [in1545_mom]; ring

theorem in1545_L_C (r : ℝ) : in1545_L (Polynomial.C r) = r := by
  rw [← Polynomial.monomial_zero_left, in1545_L_monomial]; simp [in1545_mom]

theorem in1545_hermite_succ (n : ℕ) :
    (Polynomial.hermite (n+1)).map (Int.castRingHom ℝ) =
      Polynomial.X * (Polynomial.hermite n).map (Int.castRingHom ℝ) -
        Polynomial.derivative ((Polynomial.hermite n).map (Int.castRingHom ℝ)) := by
  simp only [Polynomial.hermite_succ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.derivative_map]

theorem in1545_hermite_derivative (n : ℕ) :
    Polynomial.derivative ((Polynomial.hermite (n+1)).map (Int.castRingHom ℝ)) =
      Polynomial.C ((n:ℝ)+1) * (Polynomial.hermite n).map (Int.castRingHom ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hB := in1545_hermite_succ n
    rw [in1545_hermite_succ (n+1), Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, one_mul, ih, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add]
    have hc : Polynomial.C (((n+1:ℕ):ℝ)+1) = Polynomial.C ((n:ℝ)+1) + 1 := by
      push_cast; simp
    rw [hc]
    linear_combination (-(Polynomial.C ((n:ℝ)+1))) * hB

theorem in1545_hermite_comp_neg (n : ℕ) :
    ((Polynomial.hermite n).map (Int.castRingHom ℝ)).comp (-Polynomial.X) =
      Polynomial.C ((-1:ℝ)^n) * (Polynomial.hermite n).map (Int.castRingHom ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : (Polynomial.derivative ((Polynomial.hermite n).map (Int.castRingHom ℝ))).comp (-Polynomial.X) =
        -(Polynomial.C ((-1:ℝ)^n) * Polynomial.derivative ((Polynomial.hermite n).map (Int.castRingHom ℝ))) := by
      have h := Polynomial.derivative_comp ((Polynomial.hermite n).map (Int.castRingHom ℝ)) (-Polynomial.X)
      rw [ih] at h
      simp only [Polynomial.derivative_neg, Polynomial.derivative_X, Polynomial.derivative_mul,
        Polynomial.derivative_C, zero_mul, zero_add, neg_mul, one_mul] at h
      linear_combination h
    rw [in1545_hermite_succ n, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp, ih, hd,
      pow_succ, Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_1]
    ring

theorem in1545_hermite_eval_neg (n : ℕ) (x : ℝ) :
    ((Polynomial.hermite n).map (Int.castRingHom ℝ)).eval (-x) =
      (-1:ℝ)^n * ((Polynomial.hermite n).map (Int.castRingHom ℝ)).eval x := by
  have h := congrArg (Polynomial.eval x) (in1545_hermite_comp_neg n)
  simpa [Polynomial.eval_comp] using h

theorem in1545_gauss (n : ℕ) (hn : 1 ≤ n) (R : Finset ℝ) (hR : R.card = n)
    (hroot : ∀ z ∈ R, ((Polynomial.hermite n).map (Int.castRingHom ℝ)).eval z = 0) :
    (∀ z ∈ R, (Polynomial.derivative ((Polynomial.hermite n).map (Int.castRingHom ℝ))).eval z ≠ 0) ∧
    ∀ P : Polynomial ℝ, P.natDegree < 2*n →
      in1545_L P = ∑ z ∈ R, (n.factorial:ℝ) /
        ((Polynomial.derivative ((Polynomial.hermite n).map (Int.castRingHom ℝ))).eval z)^2 * P.eval z := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hderiv := in1545_hermite_derivative m
  set H : Polynomial ℝ := (Polynomial.hermite (m+1)).map (Int.castRingHom ℝ) with hH
  set K : Polynomial ℝ := (Polynomial.hermite m).map (Int.castRingHom ℝ) with hK
  have hmon : H.Monic := (Polynomial.hermite_monic (m+1)).map (Int.castRingHom ℝ)
  have hdeg : H.natDegree = m+1 := by
    rw [hH, (Polynomial.hermite_monic (m+1)).natDegree_map]; exact Polynomial.natDegree_hermite
  have hKdeg : K.natDegree = m := by
    rw [hK, (Polynomial.hermite_monic m).natDegree_map]; exact Polynomial.natDegree_hermite
  let G : ℝ → Polynomial ℝ := fun z => H /ₘ (Polynomial.X - Polynomial.C z)
  have hG : ∀ z ∈ R, (Polynomial.X - Polynomial.C z) * G z = H :=
    fun z hz => Polynomial.mul_divByMonic_eq_iff_isRoot.2 (hroot z hz)
  have hGmon : ∀ z ∈ R, (G z).Monic :=
    fun z hz => (Polynomial.monic_X_sub_C z).of_mul_monic_left (by rw [hG z hz]; exact hmon)
  have hGdeg : ∀ z, (G z).natDegree = m := by
    intro z
    simp only [G]
    rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C z), Polynomial.natDegree_X_sub_C, hdeg]
    rfl
  have hGoff : ∀ z ∈ R, ∀ y ∈ R, y ≠ z → (G z).eval y = 0 := by
    intro z hz y hy hyz
    have h := congrArg (Polynomial.eval y) (hG z hz)
    rw [Polynomial.eval_mul, hroot y hy, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (sub_eq_zero.1 h) hyz
    · exact h
  have hGz : ∀ z ∈ R, (G z).eval z ≠ 0 := by
    intro z hz h0
    have h : G z = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (G z) R
      (fun y hy => by
        by_cases e : y = z
        · subst e; exact h0
        · exact hGoff z hz y hy e) (by rw [hGdeg, hR]; omega)
    exact (hGmon z hz).ne_zero h
  have hder : ∀ z ∈ R, (Polynomial.derivative H).eval z = (G z).eval z := by
    intro z hz
    have h := congrArg (fun p => (Polynomial.derivative p).eval z) (hG z hz)
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at h
    exact h.symm
  let ℓ : ℝ → Polynomial ℝ := fun z => Polynomial.C (1/(G z).eval z) * G z
  have hℓdeg : ∀ z, (ℓ z).natDegree ≤ m := fun z => (Polynomial.natDegree_C_mul_le _ _).trans (hGdeg z).le
  have hℓself : ∀ z ∈ R, (ℓ z).eval z = 1 := by
    intro z hz
    simp only [ℓ, Polynomial.eval_mul, Polynomial.eval_C]
    field_simp [hGz z hz]
  have hℓoff : ∀ z ∈ R, ∀ y ∈ R, y ≠ z → (ℓ z).eval y = 0 := by
    intro z hz y hy hyz
    simp only [ℓ, Polynomial.eval_mul, Polynomial.eval_C, hGoff z hz y hy hyz, mul_zero]
  have low : ∀ Q : Polynomial ℝ, Q.natDegree < m+1 →
      in1545_L Q = ∑ z ∈ R, in1545_L (ℓ z) * Q.eval z := by
    intro Q hQ
    have key : Q = ∑ z ∈ R, Polynomial.C (Q.eval z) * ℓ z := by
      rw [← sub_eq_zero]
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ R
      · intro y hy
        rw [Polynomial.eval_sub, Polynomial.eval_finsetSum, Finset.sum_eq_single y]
        · simp [hℓself y hy]
        · intro z hz hzy
          simp [hℓoff z hz y hy (Ne.symm hzy)]
        · intro h; exact absurd hy h
      · rw [hR]
        refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hQ ?_)
        exact lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le R _
          (fun z _ => (Polynomial.natDegree_C_mul_le _ _).trans (hℓdeg z))) (by omega)
    conv_lhs => rw [key]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]
  have ex : ∀ P : Polynomial ℝ, P.natDegree < 2*(m+1) →
      in1545_L P = ∑ z ∈ R, in1545_L (ℓ z) * P.eval z := by
    intro P hP
    have h := nodal_quadrature_doubles_polynomial_exactness in1545_L H hmon (by rw [hdeg]; omega)
      (fun i : R => (i:ℝ)) (fun i : R => in1545_L (ℓ i)) (fun i => hroot i i.2)
      (fun Q hQ => by
        rw [hH, normal_moment_functional_hermite_test in1545_L in1545_L_stein,
          Polynomial.iterate_derivative_eq_zero (by rw [hdeg] at hQ; exact hQ), map_zero])
      (fun Q hQ => by
        rw [low Q (by rw [hdeg] at hQ; exact hQ)]
        exact (Finset.sum_coe_sort R (fun z => in1545_L (ℓ z) * Q.eval z)).symm)
      P (by rw [hdeg]; exact hP)
    rw [h]
    exact Finset.sum_coe_sort R (fun z => in1545_L (ℓ z) * P.eval z)
  have hne : ∀ z ∈ R, (Polynomial.derivative H).eval z ≠ 0 := fun z hz => by
    rw [hder z hz]; exact hGz z hz
  have wt : ∀ z ∈ R, in1545_L (ℓ z) = ((m+1).factorial:ℝ) / ((Polynomial.derivative H).eval z)^2 := by
    intro z hz
    have e1 := ex (K * ℓ z) (by
      have := Polynomial.natDegree_mul_le (p := K) (q := ℓ z)
      have := hℓdeg z
      omega)
    rw [Finset.sum_eq_single z (fun y hy hyz => by
        rw [Polynomial.eval_mul, hℓoff z hz y hy hyz, mul_zero, mul_zero])
      (fun h => absurd hz h), Polynomial.eval_mul, hℓself z hz, mul_one] at e1
    have hiter : Polynomial.derivative^[m] (G z) = Polynomial.C (m.factorial:ℝ) := by
      have hd0 : (Polynomial.derivative^[m] (G z)).natDegree ≤ 0 := by
        have h := Polynomial.natDegree_iterate_derivative (G z) m
        rw [hGdeg z, Nat.sub_self] at h
        exact h
      have hc : (G z).coeff m = 1 := by
        have := (hGmon z hz).coeff_natDegree
        rwa [hGdeg z] at this
      rw [Polynomial.eq_C_of_natDegree_le_zero hd0, Polynomial.coeff_iterate_derivative]
      simp [hc, Nat.descFactorial_self]
    have e2 : in1545_L (K * ℓ z) = (m.factorial:ℝ) / (G z).eval z := by
      rw [hK, normal_moment_functional_hermite_test in1545_L in1545_L_stein m (ℓ z)]
      simp only [ℓ]
      rw [Polynomial.iterate_derivative_C_mul, hiter, ← Polynomial.C_mul, in1545_L_C]
      ring
    have hKz : (Polynomial.derivative H).eval z = ((m:ℝ)+1) * K.eval z := by
      rw [hderiv, Polynomial.eval_mul, Polynomial.eval_C]
    have hg := hGz z hz
    have hgK : (G z).eval z = ((m:ℝ)+1) * K.eval z := by rw [← hder z hz, hKz]
    have hKne : K.eval z ≠ 0 := by
      intro h; rw [h, mul_zero] at hgK; exact hg hgK
    have e3 : in1545_L (ℓ z) * K.eval z = (m.factorial:ℝ) / (G z).eval z := e1.symm.trans e2
    rw [hder z hz, Nat.factorial_succ]
    push_cast
    rw [eq_div_iff (pow_ne_zero 2 hg)]
    have e4 : in1545_L (ℓ z) * K.eval z * (G z).eval z = (m.factorial:ℝ) := by
      rw [e3]; field_simp
    have hm1 : ((m:ℝ)+1) ≠ 0 := by positivity
    rw [hgK]
    rw [hgK] at e4
    linear_combination ((m:ℝ)+1) * e4
  refine ⟨hne, fun P hP => ?_⟩
  rw [ex P hP]
  exact Finset.sum_congr rfl (fun z hz => by rw [wt z hz])

theorem in1545_pos_rule (n : ℕ) (hn : 1 ≤ n) (hev : Even n)
    [DecidableEq ℝ] [DecidablePred fun z : ℝ => 0 < z] :
    2 * (((Polynomial.hermite n).map (Int.castRingHom ℝ)).roots.toFinset.filter (fun z => 0 < z)).card = n ∧
    (∀ z ∈ ((Polynomial.hermite n).map (Int.castRingHom ℝ)).roots.toFinset,
      (Polynomial.derivative ((Polynomial.hermite n).map (Int.castRingHom ℝ))).eval z ≠ 0) ∧
    ∀ P : Polynomial ℝ, P.natDegree < n →
      in1545_L (P.comp (Polynomial.X^2)) =
        2 * ∑ z ∈ ((Polynomial.hermite n).map (Int.castRingHom ℝ)).roots.toFinset.filter (fun z => 0 < z),
          (n.factorial:ℝ) /
            ((Polynomial.derivative ((Polynomial.hermite n).map (Int.castRingHom ℝ))).eval z)^2 *
              P.eval (z^2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hmodd : Odd m := by
    rcases Nat.even_or_odd m with h | h
    · exact absurd hev (Nat.not_even_iff_odd.2 h.add_one)
    · exact h
  have hderiv := in1545_hermite_derivative m
  have hpar := in1545_hermite_eval_neg (m+1)
  have hparK := in1545_hermite_eval_neg m
  set H : Polynomial ℝ := (Polynomial.hermite (m+1)).map (Int.castRingHom ℝ) with hH
  set K : Polynomial ℝ := (Polynomial.hermite m).map (Int.castRingHom ℝ) with hK
  have hmon : H.Monic := (Polynomial.hermite_monic (m+1)).map (Int.castRingHom ℝ)
  have hdeg : H.natDegree = m+1 := by
    rw [hH, (Polynomial.hermite_monic (m+1)).natDegree_map]; exact Polynomial.natDegree_hermite
  have hH0 : H ≠ 0 := hmon.ne_zero
  set R : Finset ℝ := H.roots.toFinset with hRdef
  have hroot : ∀ z ∈ R, H.eval z = 0 := fun z hz =>
    (Polynomial.mem_roots hH0).1 (Multiset.mem_toFinset.1 hz)
  have hmem : ∀ z, H.eval z = 0 → z ∈ R := fun z hz =>
    Multiset.mem_toFinset.2 ((Polynomial.mem_roots hH0).2 hz)
  have hcard : R.card = m+1 := by
    obtain ⟨s, hs, hz⟩ := in1545_hermite_roots (m+1)
    apply le_antisymm
    · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' H).trans_eq hdeg)
    · rw [← hs]; exact Finset.card_le_card (fun z hzs => hmem z (hz z hzs))
  obtain ⟨hne, hex⟩ := in1545_gauss (m+1) hn R hcard hroot
  have hsym : ∀ z ∈ R, -z ∈ R := fun z hz => hmem _ (by rw [hpar, hroot z hz, mul_zero])
  have hdsq : ∀ z : ℝ, ((Polynomial.derivative H).eval (-z))^2 = ((Polynomial.derivative H).eval z)^2 := by
    intro z
    rw [hderiv, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      hparK z, hmodd.neg_one_pow]
    ring
  have h0 : (0:ℝ) ∉ R := by
    intro h
    apply hne 0 h
    have h1 := hparK 0
    rw [hmodd.neg_one_pow, neg_zero] at h1
    have h2 : K.eval 0 = 0 := by linarith
    rw [hderiv, Polynomial.eval_mul, h2, mul_zero]
  have symsum : ∀ F : ℝ → ℝ, (∀ z, F (-z) = F z) →
      ∑ z ∈ R, F z = 2 * ∑ z ∈ R.filter (fun z => 0 < z), F z := by
    intro F hF
    have split := Finset.sum_filter_add_sum_filter_not R (fun z => 0 < z) F
    have hneg : ∑ z ∈ R.filter (fun z => ¬ 0 < z), F z = ∑ z ∈ R.filter (fun z => 0 < z), F z := by
      refine Finset.sum_nbij' (fun z => -z) (fun z => -z) ?_ ?_ ?_ ?_ ?_
      · intro z hz
        obtain ⟨hzR, hzn⟩ := Finset.mem_filter.1 hz
        have hz0 : z ≠ 0 := fun e => h0 (e ▸ hzR)
        have : z < 0 := lt_of_le_of_ne (not_lt.1 hzn) hz0
        exact Finset.mem_filter.2 ⟨hsym z hzR, by linarith⟩
      · intro z hz
        obtain ⟨hzR, hzp⟩ := Finset.mem_filter.1 hz
        exact Finset.mem_filter.2 ⟨hsym z hzR, by linarith⟩
      · intro z _; exact neg_neg z
      · intro z _; exact neg_neg z
      · intro z _; exact (hF z).symm
    linarith
  refine ⟨?_, hne, ?_⟩
  · have h := symsum (fun _ => (1:ℝ)) (fun _ => rfl)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at h
    exact_mod_cast h.symm
  · intro P hP
    have hd : (P.comp (Polynomial.X^2)).natDegree < 2*(m+1) := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]; omega
    rw [hex _ hd, ← symsum (fun z => ((m+1).factorial:ℝ) / ((Polynomial.derivative H).eval z)^2 * P.eval (z^2))
      (fun z => by simp only [hdsq z, neg_sq])]
    exact Finset.sum_congr rfl (fun z _ => by
      rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X])

theorem in1545_enq_eq (r : ℕ) [DecidableEq ℝ] [DecidablePred fun z : ℝ => 0 < z] :
    even_normal_quadrature_positive_part r =
      ∑ z ∈ ((Polynomial.hermite (2*r)).map (Int.castRingHom ℝ)).roots.toFinset.filter (fun z => 0 < z),
        ((2*r).factorial:ℝ) /
          ((Polynomial.derivative ((Polynomial.hermite (2*r)).map (Int.castRingHom ℝ))).eval z)^2 * z := by
  unfold even_normal_quadrature_positive_part
  dsimp only
  refine Finset.sum_congr (by congr!) (fun z _ => by ring)

/-- Strict antitonicity of the Gauss–Hermite positive-part coefficients (second conjunct of the target). -/
theorem even_normal_quadrature_positive_part_strict_antitone :
    ∀ r : ℕ, 1 ≤ r → even_normal_quadrature_positive_part (r + 1) < even_normal_quadrature_positive_part r := by
  intro r hr
  obtain ⟨c1, d1, e1⟩ := in1545_pos_rule (2*(r+1)) (by omega) ⟨r+1, by ring⟩
  obtain ⟨c0, d0, e0⟩ := in1545_pos_rule (2*r) (by omega) ⟨r, by ring⟩
  rw [in1545_enq_eq (r+1), in1545_enq_eq r]
  set H1 : Polynomial ℝ := (Polynomial.hermite (2*(r+1))).map (Int.castRingHom ℝ) with hH1
  set H0 : Polynomial ℝ := (Polynomial.hermite (2*r)).map (Int.castRingHom ℝ) with hH0
  set SA : Finset ℝ := H1.roots.toFinset.filter (fun z => 0 < z) with hSA
  set SB : Finset ℝ := H0.roots.toFinset.filter (fun z => 0 < z) with hSB
  have cA : SA.card = r+1 := by omega
  have cB : SB.card = r := by omega
  have : Nonempty SB := (Finset.card_pos.1 (by omega)).to_subtype
  have key := finite_quadrature_strict_of_more_radii (A := SA) (B := SB)
    (fun i => (i:ℝ))
    (fun i => ((2*(r+1)).factorial:ℝ) / ((Polynomial.derivative H1).eval (i:ℝ))^2)
    (fun j => (j:ℝ))
    (fun j => ((2*r).factorial:ℝ) / ((Polynomial.derivative H0).eval (j:ℝ))^2)
    (fun i => div_pos (by positivity)
      (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (d1 i (Finset.mem_filter.1 i.2).1)))))
    (fun i => (Finset.mem_filter.1 i.2).2.le)
    (fun j => (Finset.mem_filter.1 j.2).2.le)
    Subtype.val_injective
    (by rw [Fintype.card_coe, Fintype.card_coe]; omega)
    (by
      intro P hP
      rw [Fintype.card_coe, cB] at hP
      have a := e1 P (by omega)
      have b := e0 P (by omega)
      have hA := Finset.sum_coe_sort SA (fun z => ((2*(r+1)).factorial:ℝ) / ((Polynomial.derivative H1).eval z)^2 * P.eval (z^2))
      have hB := Finset.sum_coe_sort SB (fun z => ((2*r).factorial:ℝ) / ((Polynomial.derivative H0).eval z)^2 * P.eval (z^2))
      rw [hA, hB]
      linarith)
  have hA := Finset.sum_coe_sort SA (fun z => ((2*(r+1)).factorial:ℝ) / ((Polynomial.derivative H1).eval z)^2 * z)
  have hB := Finset.sum_coe_sort SB (fun z => ((2*r).factorial:ℝ) / ((Polynomial.derivative H0).eval z)^2 * z)
  rw [← hA, ← hB]
  exact key

import AFTD.Prelude

/-!
# prefix_two_sparse_box_prices

Topic: combinatorics   Node: b3d30d08098c

Provenance: helper lemma. IN-2935, OP-4561. Original reduction using prices for one-sided intervals as in https://arxiv.org/pdf/2202.02217 section 4.

For finite types E,V let B>1 be real and u a real matrix on E × V with products of entries in distinct columns of each row nonpositive. Let P be a real vector valued function of prices indexed by V, continuous on the box [1,B]^V. Assume P(p)(i) ≤ P(q)(i) whenever p ≤ q in the box and p(i)=q(i). There are prices p in the box and s(e) in [−1,1] with s(e) times the price weighted row sum equal to minus its absolute value at every e. For each i, the sum of s(e)u(e,i) over e plus P(p)(i) is nonpositive if p(i)<B and nonnegative if p(i)>1.
-/

open Filter Topology

/-- A continuous pressure nondecreasing in the other prices admits box equilibrium.
Maximize total price under the closed lower complementary inequalities. -/
private theorem pb_box_equilibrium {V : Type} [Fintype V] (B : ℝ) (hB : 1 < B)
    (F : (V → ℝ) → V → ℝ)
    (hc : ContinuousOn F (Set.Icc (fun _ : V => (1:ℝ)) (fun _ => B)))
    (hm : ∀ p ∈ Set.Icc (fun _ : V => (1:ℝ)) (fun _ => B),
      ∀ q ∈ Set.Icc (fun _ : V => (1:ℝ)) (fun _ => B),
      p ≤ q → ∀ i, p i = q i → F p i ≤ F q i) :
    ∃ p ∈ Set.Icc (fun _ : V => (1:ℝ)) (fun _ => B),
      (∀ i, p i < B → F p i ≤ 0) ∧ (∀ i, 1 < p i → 0 ≤ F p i) := by
  classical
  let D := Set.Icc (fun _ : V => (1:ℝ)) (fun _ => B)
  let S := {p ∈ D | ∀ i, 0 ≤ (p i - 1) * F p i}
  have hS : IsCompact S := by
    have hr : ContinuousOn (fun p => (p - (fun _ : V => (1:ℝ))) * F p) D :=
      (continuousOn_id.sub continuousOn_const).mul hc
    have hs : IsClosed S :=
      isClosed_Icc.isClosed_le (continuousOn_const (c := (0 : V → ℝ))) hr
    exact (show IsCompact D from isCompact_Icc).of_isClosed_subset hs (fun p hp => hp.1)
  have hne : S.Nonempty := by
    refine ⟨fun _ => 1, ⟨le_rfl, fun _ => hB.le⟩, fun i => ?_⟩
    simp
  obtain ⟨p, ⟨hp, hpF⟩, hmax⟩ :=
    hS.exists_isMaxOn hne (f := fun p => ∑ i, p i) (by fun_prop)
  refine ⟨p, hp, ?_, fun i hi => nonneg_of_mul_nonneg_right (hpF i) (sub_pos.mpr hi)⟩
  intro i hi
  by_contra! he
  let q : ℝ → V → ℝ := fun t => Function.update p i t
  have hq : Continuous q := continuous_const.update i continuous_id
  have hl : Tendsto q (𝓝[>] (p i)) (𝓝 p) := by
    simpa [q] using (hq.continuousAt (x := p i)).continuousWithinAt.tendsto
      (s := Set.Ioi (p i))
  have hin : ∀ᶠ t in 𝓝[>] (p i), p i < t ∧ p ≤ q t ∧ q t ∈ D := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hi)]
      with t ht htB
    have hpq : p ≤ q t := by
      intro j
      by_cases hj : j = i
      · simpa [hj, q] using (show p i < t from ht).le
      · simp [q, hj]
    refine ⟨ht, hpq, hp.1.trans hpq, fun j => ?_⟩
    by_cases hj : j = i
    · simpa [hj, q] using (show t < B from htB).le
    · simpa [q, hj] using (show p j ≤ B from hp.2 j)
  have hqd : Tendsto q (𝓝[>] (p i)) (𝓝[D] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl, hin.mono fun _ ht => ht.2.2⟩
  have hpos : ∀ᶠ t in 𝓝[>] (p i), 0 < F (q t) i :=
    (tendsto_pi_nhds.mp ((hc p hp).tendsto.comp hqd) i).eventually (Ioi_mem_nhds he)
  obtain ⟨t, ⟨ht, hpq, hqt⟩, htF⟩ := (hin.and hpos).exists
  have hs : q t ∈ S := by
    refine ⟨hqt, fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      exact mul_nonneg (sub_nonneg.mpr (hqt.1 i)) htF.le
    · have hjq : p j = q t j := by simp [q, hj]
      have hfj := hm p hp (q t) hqt hpq j hjq
      rw [← hjq]
      exact (hpF j).trans (mul_le_mul_of_nonneg_left hfj (sub_nonneg.mpr (hp.1 j)))
  have hle : (∑ j, q t j) ≤ ∑ j, p j := hmax hs
  apply (not_lt_of_ge hle)
  exact Finset.sum_lt_sum (fun j _ => hpq j) ⟨i, Finset.mem_univ _, by simpa [q] using ht⟩

/-- A continuous regularization of the minimizing sign is antitone. -/
private theorem pb_price_sign_anti {δ x y : ℝ} (hd : 0 < δ) (hxy : x ≤ y) :
    -y / (|y| + δ) ≤ -x / (|x| + δ) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hcross : x * |y| ≤ |x| * y := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]
    rcases le_total 0 y with hy | hy
    · exact (mul_nonpos_of_nonpos_of_nonneg hx (abs_nonneg _)).trans
        (mul_nonneg (abs_nonneg _) hy)
    · rw [abs_of_nonpos hx, abs_of_nonpos hy, mul_neg, neg_mul]
  linarith only [hcross, mul_le_mul_of_nonneg_right hxy hd.le]

private theorem pb_price_sign_mono {δ c x y : ℝ} (hd : 0 < δ) (h : c * y ≤ c * x) :
    -x / (|x| + δ) * c ≤ -y / (|y| + δ) * c := by
  rcases lt_trichotomy c 0 with hc | hc | hc
  · exact mul_le_mul_of_nonpos_right
      (pb_price_sign_anti hd ((mul_le_mul_left_of_neg hc).mp h)) hc.le
  · simp [hc]
  · exact mul_le_mul_of_nonneg_right (pb_price_sign_anti hd (le_of_mul_le_mul_left h hc)) hc.le

private theorem pb_price_regularized {E V : Type} [Fintype E] [Fintype V]
    (B : ℝ) (hB : 1 < B)
    (u : E → V → ℝ) (hu : ∀ e i j, i ≠ j → u e i * u e j ≤ 0)
    (P : (V → ℝ) → V → ℝ)
    (hc : ContinuousOn P (Set.Icc (fun _ : V => (1:ℝ)) (fun _ => B)))
    (hm : ∀ p ∈ Set.Icc (fun _ : V => (1:ℝ)) (fun _ => B),
      ∀ q ∈ Set.Icc (fun _ : V => (1:ℝ)) (fun _ => B),
      p ≤ q → ∀ i, p i = q i → P p i ≤ P q i)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ (p : V → ℝ) (s : E → ℝ), p ∈ Set.Icc (fun _ => 1) (fun _ => B) ∧
      (∀ e, |s e| ≤ 1) ∧
      (∀ e, s e * (|∑ i, u e i * p i| + δ) = -(∑ i, u e i * p i)) ∧
      (∀ i, p i < B → (∑ e, s e * u e i) + P p i ≤ 0) ∧
      (∀ i, 1 < p i → 0 ≤ (∑ e, s e * u e i) + P p i) := by
  let D := Set.Icc (fun _ : V => (1:ℝ)) (fun _ => B)
  let d (p : V → ℝ) e := ∑ i, u e i * p i
  let s (p : V → ℝ) e := -d p e / (|d p e| + δ)
  let F (p : V → ℝ) i := (∑ e, s p e * u e i) + P p i
  have hf : ContinuousOn F D := by
    have hs (e) : Continuous (fun p => s p e) := by
      have hde : Continuous (fun p => d p e) := by unfold d; fun_prop
      exact hde.neg.div (hde.abs.add continuous_const) (fun _ => by positivity)
    have hsum : Continuous (fun p i => ∑ e, s p e * u e i) := by fun_prop
    exact hsum.continuousOn.add hc
  have hfmono : ∀ p ∈ D, ∀ q ∈ D, p ≤ q → ∀ i, p i = q i → F p i ≤ F q i := by
    intro p hp q hq hpq i hi
    apply add_le_add _ (hm _ hp _ hq hpq i hi)
    apply Finset.sum_le_sum
    intro e _
    apply pb_price_sign_mono hd
    unfold d
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : i = j
    · subst j
      rw [hi]
    · rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonpos_left (hpq j) (hu _ _ _ hj)
  obtain ⟨p, hp, hupp, hlow⟩ := pb_box_equilibrium B hB F hf hfmono
  refine ⟨p, s p, hp, ?_, ?_, hupp, hlow⟩
  · intro e
    unfold s
    rw [abs_div, abs_neg, abs_of_pos (show 0 < |d p e| + δ by positivity)]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right hd.le)
  · intro e
    exact div_mul_cancel₀ (-d p e) (show |d p e| + δ ≠ 0 by positivity)

theorem prefix_two_sparse_box_prices {E V : Type} [Fintype E] [Fintype V]
    (B : ℝ) (hB : 1 < B)
    (u : E → V → ℝ) (hu : ∀ e i j, i ≠ j → u e i * u e j ≤ 0)
    (P : (V → ℝ) → V → ℝ)
    (hc : ContinuousOn P (Set.Icc (fun _ : V => (1:ℝ)) (fun _ => B)))
    (hm : ∀ p ∈ Set.Icc (fun _ : V => (1:ℝ)) (fun _ => B),
      ∀ q ∈ Set.Icc (fun _ : V => (1:ℝ)) (fun _ => B),
      p ≤ q → ∀ i, p i = q i → P p i ≤ P q i) :
    ∃ (p : V → ℝ) (s : E → ℝ), (∀ i, 1 ≤ p i ∧ p i ≤ B) ∧
      (∀ e, |s e| ≤ 1) ∧
      (∀ e, s e * (∑ i, u e i * p i) = -|∑ i, u e i * p i|) ∧
      (∀ i, p i < B → (∑ e, s e * u e i) + P p i ≤ 0) ∧
      (∀ i, 1 < p i → 0 ≤ (∑ e, s e * u e i) + P p i) := by
  let D := Set.Icc (fun _ : V => (1 : ℝ)) (fun _ => B)
  let T := Set.Icc (fun _ : E => (-1 : ℝ)) (fun _ => 1)
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : 0 < δ n := by unfold δ; positivity
  choose p s hp hs heq hupp hlow using fun n => pb_price_regularized B hB u hu P hc hm (δ n) (hd n)
  have hin (n : ℕ) : (p n, s n) ∈ D ×ˢ T :=
    ⟨hp n, fun e => (abs_le.mp (hs n e)).1, fun e => (abs_le.mp (hs n e)).2⟩
  have hcomp : IsCompact (D ×ˢ T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨x, hx, φ, hφ, ht⟩ := hcomp.tendsto_subseq hin
  have htp : Tendsto (fun n => p (φ n)) atTop (𝓝 x.1) := ht.fst_nhds
  have hts : Tendsto (fun n => s (φ n)) atTop (𝓝 x.2) := ht.snd_nhds
  have htd : Tendsto (fun n => δ (φ n)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have htpD : Tendsto (fun n => p (φ n)) atTop (𝓝[D] x.1) :=
    tendsto_nhdsWithin_iff.mpr ⟨htp, Eventually.of_forall fun n => hp (φ n)⟩
  have htF (i : V) :
      Tendsto (fun n => (∑ e, s (φ n) e * u e i) + P (p (φ n)) i) atTop
        (𝓝 ((∑ e, x.2 e * u e i) + P x.1 i)) := by
    refine Tendsto.add ?_ (tendsto_pi_nhds.mp ((hc _ hx.1).tendsto.comp htpD) i)
    apply tendsto_finsetSum
    intro e _
    exact (tendsto_pi_nhds.mp hts e).mul tendsto_const_nhds
  refine ⟨x.1, x.2, fun i => ⟨hx.1.1 i, hx.1.2 i⟩,
    fun e => abs_le.mpr ⟨hx.2.1 e, hx.2.2 e⟩, ?_, ?_, ?_⟩
  · intro e
    have htz : Tendsto (fun n => ∑ i, u e i * p (φ n) i) atTop (𝓝 (∑ i, u e i * x.1 i)) := by
      apply tendsto_finsetSum
      intro i _
      exact tendsto_const_nhds.mul (tendsto_pi_nhds.mp htp i)
    have he := tendsto_nhds_unique_of_eventuallyEq
      ((tendsto_pi_nhds.mp hts e).mul (htz.abs.add htd)) htz.neg
      (Eventually.of_forall fun n => heq (φ n) e)
    rw [add_zero] at he
    rcases le_total 0 (∑ i, u e i * x.1 i) with h | h
    · rw [abs_of_nonneg h] at he ⊢
      exact he
    · rw [abs_of_nonpos h, mul_neg] at he
      rw [abs_of_nonpos h, neg_neg]
      exact neg_injective he
  · intro i hi
    apply le_of_tendsto (htF i)
    filter_upwards [(tendsto_pi_nhds.mp htp i).eventually (Iio_mem_nhds hi)] with n hn
    exact hupp (φ n) i hn
  · intro i hi
    apply ge_of_tendsto (htF i)
    filter_upwards [(tendsto_pi_nhds.mp htp i).eventually (Ioi_mem_nhds hi)] with n hn
    exact hlow (φ n) i hn

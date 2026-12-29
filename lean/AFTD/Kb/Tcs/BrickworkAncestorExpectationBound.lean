import AFTD.Prelude
import AFTD.Kb.Tcs.BinomialMomentExpansion
import AFTD.Kb.Tcs.ChooseCardEqSumIndicator
import AFTD.Kb.Tcs.BinomialExpansionPowSubOneOfLe

/-!
# brickwork_ancestor_expectation_bound

Topic: quantum   Node: 6486d5bb1df4

Provenance: formalization of a published result. Source: arXiv:2612.34759 Lemma 5

Let n and L be positive natural numbers with n even and L ≥ 1, and let q > 1 be a real number. Let (Ω, μ) be a probability space with probability measure μ, and let A : Ω → Finset ℕ be a random subset such that for all ω, A(ω) is a subset of the even natural numbers in [1, n). If for every finite subset S of the even natural numbers in [1, n), the probability measure μ({ω | S ⊆ A(ω)}).toReal is at most (2 * q / (q^2 + 1))^(S.card * L), and the function ω ↦ (1 + (q + 1)^2 / (q - 1)^2)^((A(ω)).card) - 1 is integrable with respect to μ, then the integral ∫ ω, ((1 + (q + 1)^2 / (q - 1)^2)^((A(ω)).card) - 1) ∂μ is at most (1 + ((q + 1)^2 / (q - 1)^2) * (2 * q / (q^2 + 1))^L)^(n / 2) - 1.
-/

lemma brickwork_ancestor_expectation_bound_card_even_Ico_le (n : ℕ) (heven : Even n) :
    ((Finset.Ico 1 n).filter Even).card ≤ n / 2 := by
  have hinj : Set.InjOn (fun x => x / 2) ((Finset.Ico 1 n).filter Even) := by
    intro a ha b hb heq; dsimp at heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha hb
    rcases ha.2 with ⟨ka, rfl⟩; rcases hb.2 with ⟨kb, rfl⟩; omega
  have hmaps : ∀ a ∈ (Finset.Ico 1 n).filter Even, a / 2 ∈ Finset.range (n / 2) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at ha ⊢
    rcases ha.2 with ⟨ka, rfl⟩; rcases heven with ⟨m, rfl⟩
    have h1 : (ka + ka) / 2 = ka := by omega
    have h2 : (m + m) / 2 = m := by omega
    have h3 : ka + ka < m + m := ha.1.2
    rw [h1, h2]; omega
  have hle := Finset.card_le_card_of_injOn (fun x => x / 2) hmaps hinj
  simp only [Finset.card_range] at hle; exact hle

lemma brickwork_ancestor_expectation_bound_ind_le_toMeasurable_ind
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (s : Set Ω) (ω : Ω) [Decidable (ω ∈ s)] :
    (if ω ∈ s then (1 : ℝ) else 0) ≤ (MeasureTheory.toMeasurable μ s).indicator (fun _ => (1 : ℝ)) ω := by
  classical
  split_ifs with h
  · have h2 : ω ∈ MeasureTheory.toMeasurable μ s := MeasureTheory.subset_toMeasurable μ s h
    rw [Set.indicator_of_mem h2]
  · rw [Set.indicator_apply]
    split_ifs <;> linarith

lemma brickwork_ancestor_expectation_bound_integral_double_sum
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (A : Ω → Finset ℕ) (c : ℝ) (n : ℕ) (U : Finset ℕ) :
    ∫ ω, (∑ k ∈ Finset.Ico 1 (n / 2 + 1), ∑ S ∈ U.powersetCard k,
      c ^ k * (MeasureTheory.toMeasurable μ {ω | S ⊆ A ω}).indicator (fun _ => (1 : ℝ)) ω) ∂μ =
    ∑ k ∈ Finset.Ico 1 (n / 2 + 1), ∑ S ∈ U.powersetCard k,
      c ^ k * (μ {ω | S ⊆ A ω}).toReal := by
  have hint : ∀ k ∈ Finset.Ico 1 (n / 2 + 1), ∀ S ∈ U.powersetCard k,
      MeasureTheory.Integrable (fun ω => c ^ k * (MeasureTheory.toMeasurable μ {ω | S ⊆ A ω}).indicator (fun _ => (1 : ℝ)) ω) μ := by
    intro k _ S _
    have hs : MeasurableSet (MeasureTheory.toMeasurable μ {ω | S ⊆ A ω}) :=
      MeasureTheory.measurableSet_toMeasurable μ _
    have hi : MeasureTheory.Integrable ((MeasureTheory.toMeasurable μ {ω | S ⊆ A ω}).indicator (fun _ => (1 : ℝ))) μ := by
      rw [MeasureTheory.integrable_indicator_iff hs]
      exact MeasureTheory.integrable_const 1
    exact hi.const_mul (c ^ k)
  have hint_inner : ∀ k ∈ Finset.Ico 1 (n / 2 + 1),
      MeasureTheory.Integrable (fun ω => ∑ S ∈ U.powersetCard k,
        c ^ k * (MeasureTheory.toMeasurable μ {ω | S ⊆ A ω}).indicator (fun _ => (1 : ℝ)) ω) μ := by
    intro k hk
    exact MeasureTheory.integrable_finsetSum _ (fun S hS => hint k hk S hS)
  rw [MeasureTheory.integral_finsetSum _ hint_inner]
  apply Finset.sum_congr rfl
  intro k hk
  rw [MeasureTheory.integral_finsetSum _ (fun S hS => hint k hk S hS)]
  apply Finset.sum_congr rfl
  intro S _
  rw [MeasureTheory.integral_const_mul]
  have hs : MeasurableSet (MeasureTheory.toMeasurable μ {ω | S ⊆ A ω}) :=
    MeasureTheory.measurableSet_toMeasurable μ _
  rw [MeasureTheory.integral_indicator hs]
  rw [MeasureTheory.setIntegral_const (1 : ℝ)]
  simp only [smul_eq_mul, mul_one, MeasureTheory.Measure.real_def]
  rw [MeasureTheory.measure_toMeasurable]

open scoped BigOperators ProbabilityTheory MeasureTheory in
/-- Expectation bound on the ancestor moment (1+c)^|A| - 1 in random brickwork circuits (Lemma 5 of arXiv:2612.34759). -/
theorem brickwork_ancestor_expectation_bound
    (n L : ℕ) (q : ℝ) (hn : 0 < n) (heven : Even n) (hL : 1 ≤ L) (hq : 1 < q)
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (A : Ω → Finset ℕ)
    (h_even : ∀ ω, A ω ⊆ (Finset.Ico 1 n).filter Even)
    (h_prob : ∀ (S : Finset ℕ), S ⊆ (Finset.Ico 1 n).filter Even →
      (μ {ω | S ⊆ A ω}).toReal ≤ (2 * q / (q ^ 2 + 1)) ^ (S.card * L))
    (h_int : MeasureTheory.Integrable (fun ω => (1 + (q + 1) ^ 2 / (q - 1) ^ 2) ^ (A ω).card - 1) μ) :
    (∫ ω, ((1 + (q + 1) ^ 2 / (q - 1) ^ 2) ^ (A ω).card - 1) ∂μ) ≤
      (1 + ((q + 1) ^ 2 / (q - 1) ^ 2) * (2 * q / (q ^ 2 + 1)) ^ L) ^ (n / 2) - 1 := by
  set c := (q + 1) ^ 2 / (q - 1) ^ 2
  set r := 2 * q / (q ^ 2 + 1)
  set U := (Finset.Ico 1 n).filter Even
  have hc : 0 ≤ c := by positivity
  have hr : 0 ≤ r := by positivity
  have hU_card : U.card ≤ n / 2 := brickwork_ancestor_expectation_bound_card_even_Ico_le n heven
  let g : Ω → ℝ := fun ω => ∑ k ∈ Finset.Ico 1 (n / 2 + 1), ∑ S ∈ U.powersetCard k,
    c ^ k * (MeasureTheory.toMeasurable μ {ω' | S ⊆ A ω'}).indicator (fun _ => (1 : ℝ)) ω
  have hint : ∀ k ∈ Finset.Ico 1 (n / 2 + 1), ∀ S ∈ U.powersetCard k,
      MeasureTheory.Integrable (fun ω => c ^ k * (MeasureTheory.toMeasurable μ {ω' | S ⊆ A ω'}).indicator (fun _ => (1 : ℝ)) ω) μ := by
    intro k _ S _
    have hs : MeasurableSet (MeasureTheory.toMeasurable μ {ω' | S ⊆ A ω'}) :=
      MeasureTheory.measurableSet_toMeasurable μ _
    have hi : MeasureTheory.Integrable ((MeasureTheory.toMeasurable μ {ω' | S ⊆ A ω'}).indicator (fun _ => (1 : ℝ))) μ := by
      rw [MeasureTheory.integrable_indicator_iff hs]
      exact MeasureTheory.integrable_const 1
    exact hi.const_mul (c ^ k)
  have hint_g : MeasureTheory.Integrable g μ := by
    apply MeasureTheory.integrable_finsetSum
    intro k hk
    apply MeasureTheory.integrable_finsetSum
    intro S hS
    exact hint k hk S hS
  have h_le : ∀ ω, (1 + c) ^ (A ω).card - 1 ≤ g ω := by
    intro ω
    have hA_sub : A ω ⊆ U := h_even ω
    have hA_card : (A ω).card ≤ n / 2 := (Finset.card_le_card hA_sub).trans hU_card
    rw [binomial_expansion_pow_sub_one_of_le (A ω).card (n / 2) hA_card c]
    apply Finset.sum_le_sum
    intro k hk
    rw [choose_card_eq_sum_indicator U (A ω) hA_sub k]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro S hS
    rw [mul_comm]
    have hck : 0 ≤ c ^ k := by positivity
    have hind := brickwork_ancestor_expectation_bound_ind_le_toMeasurable_ind μ {ω' | S ⊆ A ω'} ω
    change (if S ⊆ A ω then (1 : ℝ) else 0) ≤ _ at hind
    exact mul_le_mul_of_nonneg_left hind hck
  have h_mono : (∫ ω, ((1 + c) ^ (A ω).card - 1) ∂μ) ≤ ∫ ω, g ω ∂μ :=
    MeasureTheory.integral_mono h_int hint_g h_le
  have h_int_g_eq : (∫ ω, g ω ∂μ) =
      ∑ k ∈ Finset.Ico 1 (n / 2 + 1), ∑ S ∈ U.powersetCard k, c ^ k * (μ {ω | S ⊆ A ω}).toReal :=
    brickwork_ancestor_expectation_bound_integral_double_sum μ A c n U
  have h1 : ∀ k ∈ Finset.Ico 1 (n / 2 + 1),
      (∑ S ∈ U.powersetCard k, c ^ k * (μ {ω | S ⊆ A ω}).toReal) ≤
      (U.card.choose k : ℝ) * (c * r ^ L) ^ k := by
    intro k hk
    have h_term : ∀ S ∈ U.powersetCard k, c ^ k * (μ {ω | S ⊆ A ω}).toReal ≤ (c * r ^ L) ^ k := by
      intro S hS
      have hS_sub := (Finset.mem_powersetCard.mp hS).1
      have hS_card := (Finset.mem_powersetCard.mp hS).2
      have hp := h_prob S hS_sub
      rw [hS_card] at hp
      have hck : 0 ≤ c ^ k := by positivity
      have hmul := mul_le_mul_of_nonneg_left hp hck
      have h_eq : c ^ k * r ^ (k * L) = (c * r ^ L) ^ k := by
        rw [mul_pow, ← pow_mul, mul_comm k L]
      linarith
    have hsum := Finset.sum_le_sum h_term
    have hcard : ∑ S ∈ U.powersetCard k, (c * r ^ L) ^ k = (U.card.choose k : ℝ) * (c * r ^ L) ^ k := by
      simp [Finset.card_powersetCard]
    linarith
  have h2 := Finset.sum_le_sum h1
  have h3 : ∑ k ∈ Finset.Ico 1 (n / 2 + 1), (U.card.choose k : ℝ) * (c * r ^ L) ^ k =
      (1 + c * r ^ L) ^ U.card - 1 := by
    exact (binomial_expansion_pow_sub_one_of_le U.card (n / 2) hU_card (c * r ^ L)).symm
  have h4 : 1 ≤ 1 + c * r ^ L := by
    have : 0 ≤ c * r ^ L := by positivity
    linarith
  have h5 : (1 + c * r ^ L) ^ U.card ≤ (1 + c * r ^ L) ^ (n / 2) :=
    pow_le_pow_right₀ h4 hU_card
  linarith

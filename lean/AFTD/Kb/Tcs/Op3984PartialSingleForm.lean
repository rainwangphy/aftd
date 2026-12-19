import AFTD.Prelude
import AFTD.Kb.Tcs.G

/-!
# op_3984_partial_single_form

Topic: combinatorics   Node: 8f8370d7fcf3

Provenance: formalization of a published result. Source: arXiv:2612.29378 after Theorem 5.1

Let n be a positive integer, p_deg a positive integer, and c : Fin n → ℕ a sequence of nonnegative integers. Let K be a field of prime characteristic p with p_deg < p. Let L be a linear form in MvPolynomial (Fin n) K, i.e., a multivariate polynomial that is homogeneous of degree 1. Let J ⊆ Fin n be the set of variable indices j such that x_j appears with nonzero coefficient in L. If p_deg ≤ ∑ j ∈ J, c j, then there exists a multi-index α : Fin n →₀ ℕ with α j ≤ c j for all j ∈ Fin n such that the coefficient of the monomial x^α in L^p_deg is nonzero in K.
-/

theorem op_3984_multinomial_not_dvd {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (p : ℕ) [Fact (Nat.Prime p)] (hp : ∑ i ∈ s, f i < p) :
    ¬ (p ∣ Nat.multinomial s f) := by
  intro hdvd
  have hspec := Nat.multinomial_spec s f
  have hfac : p ∣ (∑ i ∈ s, f i).factorial := by
    rw [← hspec]
    exact dvd_mul_of_dvd_right hdvd _
  rw [Nat.Prime.dvd_factorial (Fact.out : Nat.Prime p)] at hfac
  omega

theorem op_3984_partial_single_form_exists_bounded
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℕ) (d : ℕ)
    (hd : d ≤ ∑ i ∈ s, c i) :
    ∃ f : ι → ℕ, (∀ i ∈ s, f i ≤ c i) ∧ (∀ i ∉ s, f i = 0) ∧ ∑ i ∈ s, f i = d := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
      simp only [Finset.sum_empty, nonpos_iff_eq_zero] at hd
      exact ⟨fun _ => 0, by simp, by simp, by simp [hd]⟩
  | insert a s ha ih =>
      rw [Finset.sum_insert ha] at hd
      by_cases h : d ≤ ∑ i ∈ s, c i
      · obtain ⟨f, hle, hzero, hsum⟩ := ih d h
        refine ⟨f, ?_, ?_, ?_⟩
        · intro i hi
          rcases Finset.mem_insert.mp hi with hin | hi
          · rw [hin, hzero a ha]
            exact Nat.zero_le _
          · exact hle i hi
        · intro i hi
          exact hzero i (fun his => hi (Finset.mem_insert_of_mem his))
        · rw [Finset.sum_insert ha, hzero a ha, zero_add, hsum]
      · push Not at h
        obtain ⟨f, hle, hzero, hsum⟩ := ih (∑ i ∈ s, c i) le_rfl
        let g : ι → ℕ := Function.update f a (d - ∑ i ∈ s, c i)
        have hg_s : ∀ i ∈ s, g i = f i := by
          intro i hi
          have hne : i ≠ a := by
            intro hia
            have hi' := hi
            rw [hia] at hi'
            exact ha hi'
          exact Function.update_of_ne hne (d - ∑ i ∈ s, c i) f
        refine ⟨g, ?_, ?_, ?_⟩
        · intro i hi
          rcases Finset.mem_insert.mp hi with hin | hi
          · rw [hin]
            simp only [g, Function.update_self]
            exact Nat.sub_le_of_le_add hd
          · rw [hg_s i hi]
            exact hle i hi
        · intro i hi
          have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a s)
          have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
          simp only [g, Function.update_of_ne hia]
          exact hzero i his
        · rw [Finset.sum_insert ha]
          have hsumg : ∑ i ∈ s, g i = ∑ i ∈ s, f i := Finset.sum_congr rfl hg_s
          rw [hsumg, hsum]
          simp only [g, Function.update_self]
          exact Nat.sub_add_cancel (le_of_lt h)

/-- Weighted permanent nonvanishing for a single linear form in prime characteristic exceeding the degree. -/
theorem op_3984_partial_single_form
    (n : ℕ) (hn : 0 < n)
    (p_deg : ℕ) (hp_pos : 0 < p_deg)
    (c : Fin n → ℕ)
    (p : ℕ) [Fact (Nat.Prime p)]
    (K : Type*) [Field K] [DecidableEq K] [CharP K p]
    (hp : p_deg < p)
    (L : MvPolynomial (Fin n) K) (hL : MvPolynomial.IsHomogeneous L 1)
    (hS : p_deg ≤ ∑ j ∈ Finset.filter (fun j => MvPolynomial.coeff (Finsupp.single j 1) L ≠ 0) Finset.univ, c j) :
    ∃ α : Fin n →₀ ℕ, (∀ j, α j ≤ c j) ∧ MvPolynomial.coeff α (L ^ p_deg) ≠ 0 := by
  classical
  let a : Fin n → K := fun j => MvPolynomial.coeff (Finsupp.single j 1) L
  let J : Finset (Fin n) := Finset.univ.filter (fun j => a j ≠ 0)
  have hSJ : p_deg ≤ ∑ j ∈ J, c j := by
    simpa [J, a] using hS
  have hL_eq : L = ∑ j ∈ J, MvPolynomial.C (a j) * MvPolynomial.X j := by
    ext d
    rw [MvPolynomial.coeff_sum]
    by_cases hd : d.degree = 1
    · have hdmem : d ∈ Set.range (fun j : Fin n => Finsupp.single j (1 : ℕ)) := by
        rw [Finsupp.range_single_one]
        exact hd
      obtain ⟨i, rfl⟩ := hdmem
      simp only [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial]
      symm
      change (∑ x with a x ≠ 0,
        if (Finsupp.single x (1 : ℕ)) = Finsupp.single i 1 then a x else 0) = a i
      by_cases hai : a i = 0
      · rw [hai]
        apply Finset.sum_eq_zero
        intro j hj
        rw [if_neg]
        intro hEq
        have hji : j = i := (Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp hEq
        subst j
        exact (Finset.mem_filter.mp hj).2 hai
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j hj hji
          rw [if_neg]
          intro hEq
          exact hji ((Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp hEq)
        · intro hi
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩) hi
    · have hLcoeff : MvPolynomial.coeff d L = 0 := hL.coeff_eq_zero hd
      rw [hLcoeff]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial, if_neg]
      intro hEq
      apply hd
      rw [← hEq]
      simp
  obtain ⟨f, hfc, hfzero, hfsum⟩ := op_3984_partial_single_form_exists_bounded J c p_deg hSJ
  let α : Fin n →₀ ℕ := Finsupp.indicator J (fun j _ => f j)
  have hα_le : ∀ j, α j ≤ c j := by
    intro j
    by_cases hj : j ∈ J
    · have hαj : α j = f j := by
        simp [α, Finsupp.indicator_apply, hj]
      rw [hαj]
      exact hfc j hj
    · have hαj : α j = 0 := by
        simp [α, Finsupp.indicator_apply, hj]
      rw [hαj]
      exact Nat.zero_le _
  refine ⟨α, hα_le, ?_⟩
  have hf_mem : f ∈ J.piAntidiag p_deg := by
    rw [Finset.mem_piAntidiag]
    exact ⟨hfsum, fun j hfj => by_contra fun hj => hfj (hfzero j hj)⟩
  have hpoweq : L ^ p_deg = ∑ k ∈ J.piAntidiag p_deg,
      (Nat.multinomial J k : MvPolynomial (Fin n) K) *
        ∏ j ∈ J, (MvPolynomial.C (a j) * MvPolynomial.X j) ^ k j := by
    rw [hL_eq]
    exact Finset.sum_pow_eq_sum_piAntidiag J
      (fun j => MvPolynomial.C (a j) * MvPolynomial.X j) p_deg
  have hprod_formula : ∀ k : Fin n → ℕ,
      ∏ j ∈ J, (MvPolynomial.C (a j) * MvPolynomial.X j) ^ k j =
        MvPolynomial.monomial (Finsupp.indicator J (fun i _ => k i))
          (∏ j ∈ J, a j ^ k j) := by
    intro k
    calc
      ∏ j ∈ J, (MvPolynomial.C (a j) * MvPolynomial.X j) ^ k j
          = ∏ j ∈ J, MvPolynomial.monomial (Finsupp.single j (k j)) (a j ^ k j) := by
            apply Finset.prod_congr rfl
            intro j hj
            rw [mul_pow, ← MvPolynomial.C_mul_X_pow_eq_monomial]
            congr 1
            exact (MvPolynomial.C.map_pow (a j) (k j)).symm
      _ = MvPolynomial.monomial (∑ j ∈ J, Finsupp.single j (k j))
            (∏ j ∈ J, a j ^ k j) := by
            rw [MvPolynomial.monomial_sum_prod]
      _ = MvPolynomial.monomial (Finsupp.indicator J (fun i _ => k i))
            (∏ j ∈ J, a j ^ k j) := by
            have hsum_ind : (∑ j ∈ J, Finsupp.single j (k j)) =
                Finsupp.indicator J (fun i _ => k i) := by
              ext i
              simp only [Finset.sum_apply, Finsupp.coe_finsetSum, Finsupp.single_apply,
                Finsupp.indicator_apply]
              by_cases hi : i ∈ J
              · simp [hi]
              · simp [hi]
            rw [hsum_ind]
  have hterm : ∀ k ∈ J.piAntidiag p_deg,
      MvPolynomial.coeff α
        ((Nat.multinomial J k : MvPolynomial (Fin n) K) *
          ∏ j ∈ J, (MvPolynomial.C (a j) * MvPolynomial.X j) ^ k j) =
        if k = f then (Nat.multinomial J f : K) * ∏ j ∈ J, a j ^ f j else 0 := by
    intro k hk
    rw [hprod_formula k, ← MvPolynomial.C_eq_coe_nat, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_monomial]
    by_cases hkf : k = f
    · subst hkf
      simp [α]
    · have hind : Finsupp.indicator J (fun i _ => k i) ≠ α := by
        intro heq
        apply hkf
        funext i
        by_cases hi : i ∈ J
        · have := DFunLike.congr_fun heq i
          simpa [α, Finsupp.indicator_apply, hi] using this
        · have hki : k i = 0 := by
            by_contra hne
            exact hi ((Finset.mem_piAntidiag.mp hk).2 i hne)
          rw [hki, hfzero i hi]
      rw [if_neg hind, if_neg hkf, mul_zero]
  have hcoeff : MvPolynomial.coeff α (L ^ p_deg) =
      (Nat.multinomial J f : K) * ∏ j ∈ J, a j ^ f j := by
    rw [hpoweq, MvPolynomial.coeff_sum, Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hf_mem]
  rw [hcoeff, mul_ne_zero_iff]
  refine ⟨?_, ?_⟩
  · intro hzero
    rw [CharP.cast_eq_zero_iff K p] at hzero
    exact op_3984_multinomial_not_dvd J f p (by rwa [hfsum]) hzero
  · rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact pow_ne_zero _ (Finset.mem_filter.mp hj).2

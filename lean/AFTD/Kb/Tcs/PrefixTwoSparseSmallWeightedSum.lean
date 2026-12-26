import AFTD.Prelude

/-!
# prefix_two_sparse_small_weighted_sum

Topic: combinatorics   Node: e4b1dea39756

Provenance: helper lemma. OP-4561, IN-2865. For prefix_two_sparse_signed_moment_barrier, a limitation on combining local signings by Fourier expansion.

For any real B, positive real ε and positive integer K, some positive N works for any set and positive linear functional L on real functions on that set. If the L values of squared prefix sums of a sequence of functions over an interval of N natural indices are at most B, there is a weighted sum on that interval with coefficients in [0,1], equal to one throughout some K consecutive positions, whose square has L value at most ε.
-/

open Finset

theorem prefix_two_sparse_small_weighted_sum (B ε : ℝ) (he : 0 < ε) (K : ℕ) (hk : 0 < K) :
    ∃ N : ℕ, 0 < N ∧
      ∀ (α : Type) (L : (α → ℝ) →ₗ[ℝ] ℝ)
        (hp : ∀ f : α → ℝ, (∀ x, 0 ≤ f x) → 0 ≤ L f)
        (a : ℕ) (X : ℕ → α → ℝ),
        (∀ j, a ≤ j → j ≤ a + N → L ((∑ t ∈ Ico a j, X t) ^ 2) ≤ B) →
        ∃ (b : ℕ) (f : ℕ → ℝ), a ≤ b ∧ b + K ≤ a + N ∧
          (∀ t, 0 ≤ f t ∧ f t ≤ 1) ∧ (∀ t ∈ Ico b (b + K), f t = 1) ∧
          L ((∑ t ∈ Ico a (a + N), f t • X t) ^ 2) ≤ ε := by
  obtain ⟨l, hl⟩ := exists_nat_gt (4 * B / ε)
  have hlarge : 4 * B < (l : ℝ) * ε := (div_lt_iff₀ he).mp hl
  let N : ℕ := 2 ^ l * K
  refine ⟨N, by dsimp [N]; positivity, ?_⟩
  intro α L hp a X hB
  by_contra hnot
  -- A block of 2^r cuts starting at c has its last cut at c + 2^r*K - K.
  have hlevel : ∀ r c : ℕ, a ≤ c → c + 2 ^ r * K ≤ a + N →
      ∃ u : ℕ → ℝ, (∀ t, 0 ≤ u t ∧ u t ≤ 1) ∧
        (∀ t, t < c → u t = 1) ∧
        (∀ t, c + 2 ^ r * K ≤ t + K → u t = 0) ∧
        L ((∑ t ∈ Ico a (a + N), u t • X t) ^ 2) ≤ B - (r : ℝ) * ε / 4 := by
    intro r
    induction r with
    | zero =>
      intro c hc hend
      simp only [pow_zero, one_mul] at hend
      refine ⟨fun t => if t < c then 1 else 0, ?_, ?_, ?_, ?_⟩
      · intro t
        by_cases ht : t < c <;> simp [ht]
      · intro t ht
        exact if_pos ht
      · intro t ht
        simp only [pow_zero, one_mul] at ht
        exact if_neg (by omega)
      · have hfilter : (Ico a (a + N)).filter (fun t => t < c) = Ico a c := by
          ext t
          simp only [mem_filter, mem_Ico]
          omega
        have hsum :
            (∑ t ∈ Ico a (a + N), (if t < c then (1 : ℝ) else 0) • X t) =
              ∑ t ∈ Ico a c, X t := by
          rw [← hfilter, sum_filter]
          refine sum_congr rfl ?_
          intro t _
          by_cases ht : t < c <;> simp [ht]
        rw [hsum]
        simpa using hB c hc (by omega)
    | succ r ih =>
      intro c hc hend
      let d := c + 2 ^ r * K
      have hsize : c + 2 ^ (r + 1) * K = d + 2 ^ r * K := by
        dsimp [d]
        ring
      rw [hsize] at hend
      have hcd : c + K ≤ d := by
        have hpow : 0 < (2 : ℕ) ^ r := by positivity
        have hmul := Nat.mul_le_mul_right K (show 1 ≤ (2 : ℕ) ^ r by omega)
        dsimp [d]
        omega
      obtain ⟨u, hu, hu1, hu0, huE⟩ := ih c hc (by change d ≤ a + N; omega)
      obtain ⟨v, hv, hv1, hv0, hvE⟩ := ih d (by omega) hend
      let U : α → ℝ := ∑ t ∈ Ico a (a + N), u t • X t
      let V : α → ℝ := ∑ t ∈ Ico a (a + N), v t • X t
      change L (U ^ 2) ≤ B - (r : ℝ) * ε / 4 at huE
      change L (V ^ 2) ≤ B - (r : ℝ) * ε / 4 at hvE
      -- The right mean minus the left mean is one throughout the gap.
      have hdiff : ε < L ((V - U) ^ 2) := by
        apply lt_of_not_ge
        intro hle
        apply hnot
        refine ⟨d - K, fun t => v t - u t, by omega, by omega, ?_, ?_, ?_⟩
        · intro t
          dsimp only
          obtain ⟨huL, huR⟩ := hu t
          obtain ⟨hvL, hvR⟩ := hv t
          constructor
          · by_cases ht : t < d
            · rw [hv1 t ht]
              exact sub_nonneg.mpr huR
            · rw [hu0 t (by change d ≤ t + K; omega), sub_zero]
              exact hvL
          · exact (sub_le_self _ huL).trans hvR
        · intro t ht
          dsimp only
          obtain ⟨ht₁, ht₂⟩ := mem_Ico.mp ht
          rw [hv1 t (by omega), hu0 t (by change d ≤ t + K; omega), sub_zero]
        · simp only [sub_smul, sum_sub_distrib]
          exact hle
      refine ⟨fun t => (1 / 2 : ℝ) * (u t + v t), ?_, ?_, ?_, ?_⟩
      · intro t
        obtain ⟨huL, huR⟩ := hu t
        obtain ⟨hvL, hvR⟩ := hv t
        constructor <;> linarith only [huL, huR, hvL, hvR]
      · intro t ht
        dsimp only
        rw [hu1 t ht, hv1 t (by omega)]
        norm_num
      · intro t ht
        dsimp only
        rw [hsize] at ht
        rw [hu0 t (by change d ≤ t + K; omega), hv0 t ht]
        norm_num
      · have hmean :
            (∑ t ∈ Ico a (a + N), ((1 / 2 : ℝ) * (u t + v t)) • X t) =
              (1 / 2 : ℝ) • (U + V) := by
          dsimp only [U, V]
          rw [← sum_add_distrib, Finset.smul_sum]
          refine sum_congr rfl ?_
          intro t _
          rw [mul_smul, add_smul]
        have hid : ((1 / 2 : ℝ) • (U + V)) ^ 2 =
            (1 / 2 : ℝ) • (U ^ 2 + V ^ 2) - (1 / 4 : ℝ) • ((V - U) ^ 2) := by
          funext x
          simp only [pow_two, Pi.mul_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
            smul_eq_mul]
          ring
        rw [hmean, hid]
        simp only [map_sub, map_smul, map_add, smul_eq_mul, Nat.cast_succ]
        linarith only [huE, hvE, hdiff]
  obtain ⟨u, _, _, _, hE⟩ := hlevel l a le_rfl le_rfl
  have hnn : 0 ≤ L ((∑ t ∈ Ico a (a + N), u t • X t) ^ 2) := by
    apply hp
    intro x
    simp only [pow_two, Pi.mul_apply]
    exact mul_self_nonneg _
  linarith only [hE, hnn, hlarge]

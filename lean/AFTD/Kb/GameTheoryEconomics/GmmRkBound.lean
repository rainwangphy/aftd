import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GmmRk
import AFTD.Kb.Tcs.C

/-!
# gmm_rk_bound

Topic: social_choice   Node: 335fbb509d2a

Provenance: helper lemma. arXiv:2612.16854:283

For natural numbers n >= 2 and k >= 2, the root factor satisfies 1 + gmm_rk n k ≤ 2 + ((n : ℝ) - 2) ^ ((1 : ℝ) / (k : ℝ)).
-/

private lemma gmm_rk_bound_exists (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ∃ r : ℝ, 1 ≤ r ∧ (r - 1) * r ^ (k - 1) = (n : ℝ) - 2 := by
  set a : ℝ := (n : ℝ) - 2 with ha_def
  have ha_nonneg : 0 ≤ a := by
    have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hk_ne : k ≠ 0 := by omega
  let c : ℝ := a ^ ((1 : ℝ) / (k : ℝ))
  have hc_eq : c ^ k = a := by
    dsimp [c]
    rw [one_div]
    exact Real.rpow_inv_natCast_pow ha_nonneg hk_ne
  have hc_nonneg : 0 ≤ c := by
    dsimp [c]
    exact Real.rpow_nonneg ha_nonneg _
  let b : ℝ := 1 + c
  have hb_ge : (1 : ℝ) ≤ b := by dsimp [b]; linarith
  have hle : a ≤ (b - 1) * b ^ (k - 1) := by
    have hb1 : b - 1 = c := by dsimp [b]; ring
    rw [hb1]
    calc
      a = c ^ k := hc_eq.symm
      _ = c * c ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      _ ≤ c * b ^ (k - 1) := by
        apply mul_le_mul_of_nonneg_left _ hc_nonneg
        apply pow_le_pow_left₀ hc_nonneg
        dsimp [b]
        linarith
  have hcont : ContinuousOn (fun r : ℝ => (r - 1) * r ^ (k - 1)) (Set.Icc (1 : ℝ) b) := by
    exact ((continuous_id.sub continuous_const).continuousOn).mul
      (continuous_id.continuousOn.pow (k - 1))
  have hmem : a ∈ Set.Icc ((fun r : ℝ => (r - 1) * r ^ (k - 1)) 1)
      ((fun r : ℝ => (r - 1) * r ^ (k - 1)) b) := by
    constructor
    · simpa using ha_nonneg
    · simpa using hle
  rcases intermediate_value_Icc hb_ge hcont hmem with ⟨r, hrI, hr⟩
  refine ⟨r, hrI.1, ?_⟩
  exact hr.trans ha_def

/-- Upper bound on the root factor 1 + r_k by 2 + (n-2)^(1/k). -/
theorem gmm_rk_bound (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) : 1 + gmm_rk n k ≤ 2 + ((n : ℝ) - 2) ^ ((1 : ℝ) / (k : ℝ)) := by
  have hspec := Classical.epsilon_spec (gmm_rk_bound_exists n k hn hk)
  have h1 : 1 ≤ gmm_rk n k := hspec.1
  have heq : (gmm_rk n k - 1) * (gmm_rk n k) ^ (k - 1) = (n : ℝ) - 2 := hspec.2
  set r : ℝ := gmm_rk n k with hr_def
  set a : ℝ := (n : ℝ) - 2 with ha_def
  have ha_nonneg : 0 ≤ a := by
    have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hk_ne : k ≠ 0 := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have ht_nonneg : 0 ≤ r - 1 := by linarith
  have ht_le_r : r - 1 ≤ r := by linarith
  have hpow : (r - 1) ^ k ≤ a := by
    calc
      (r - 1) ^ k = (r - 1) * (r - 1) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      _ ≤ (r - 1) * r ^ (k - 1) := by
        apply mul_le_mul_of_nonneg_left _ ht_nonneg
        exact pow_le_pow_left₀ ht_nonneg ht_le_r (k - 1)
      _ = a := by
        rw [hr_def]
        exact heq.trans ha_def
  have hroot : r - 1 ≤ a ^ ((1 : ℝ) / (k : ℝ)) := by
    have hz : 0 ≤ (1 : ℝ) / (k : ℝ) := by positivity
    have h := Real.rpow_le_rpow (pow_nonneg ht_nonneg k) hpow hz
    have hleft : ((r - 1) ^ k) ^ ((1 : ℝ) / (k : ℝ)) = r - 1 := by
      rw [one_div]
      exact Real.pow_rpow_inv_natCast ht_nonneg hk_ne
    rwa [hleft] at h
  rw [hr_def] at hroot
  rw [ha_def] at hroot
  linarith

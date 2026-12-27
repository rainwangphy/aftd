import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsExistsMonotone
import AFTD.Kb.GameTheoryEconomics.MmsExistsMonotoneOfLe
import AFTD.Kb.GameTheoryEconomics.MmsMonotoneOfExponentialSurplus

/-!
# mms_threshold_monotone_lower_asymptotic_sequence_exists

Topic: fair_division   Node: ea2fe4706de4

Provenance: helper lemma. step towards mms_threshold_monotone_lower_asymptotic

There exists an integer sequence f(n) such that MMS allocations exist for all m' ≤ f(n) and f(n) is asymptotically n + log₂ n - o(log₂ n).
-/

/-- Core existence sequence for the asymptotic lower bound on the MMS threshold (OP-87). -/
theorem mms_threshold_monotone_lower_asymptotic_sequence_exists :
    ∃ f : ℕ → ℕ,
      (∀ᶠ n : ℕ in Filter.atTop, ∀ m' ≤ f n, mms_exists_monotone n m') ∧
      ((fun n : ℕ => (n : ℝ) + Real.logb 2 (n : ℝ) - (f n : ℝ)) =o[Filter.atTop]
        (fun n : ℕ => Real.logb 2 (n : ℝ))) := by
  let L := fun n : ℕ => Real.logb 2 (n : ℝ)
  let J := fun n => Real.logb 2 (L n)
  let c := fun n => ⌊L n - 2 * J n⌋₊
  have ht : Filter.Tendsto L Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hj : Filter.Tendsto J Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp ht
  have hs : J =o[Filter.atTop] L :=
    (Real.isLittleO_logb_id_atTop (b := 2)).comp_tendsto ht
  have ho : (fun _ : ℕ => (1 : ℝ)) =o[Filter.atTop] L :=
    (Real.isLittleO_const_logb_atTop (b := 2) (c := 1) (by norm_num)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have good : ∀ᶠ n : ℕ in Filter.atTop,
      40 ≤ L n ∧ 1 ≤ J n ∧ (c n : ℝ) ≤ L n - 2 * J n := by
    filter_upwards [ht.eventually (Filter.eventually_ge_atTop 40),
      hj.eventually (Filter.eventually_ge_atTop 1),
      hs.bound (by norm_num : (0 : ℝ) < 1/2)] with n hL hJ hb
    have hL0 : 0 ≤ L n := by linarith
    have hJ0 : 0 ≤ J n := by linarith
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hJ0,abs_of_nonneg hL0] at hb
    exact ⟨hL,hJ,Nat.floor_le (by linarith : 0 ≤ L n - 2 * J n)⟩
  refine ⟨fun n => n + c n,?_,?_⟩
  · filter_upwards [good, Filter.eventually_ge_atTop (1 : ℕ)] with n hn hn1
    obtain ⟨hL,hJ,hc⟩ := hn
    have hL0 : 0 < L n := by linarith
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn1)
    have hcn : (c n : ℝ) + 1 ≤ L n := by linarith
    have hbig : 40 * (c n+1) * 2^(c n) ≤ n := by
      have hreal : (40 : ℝ) * ((c n : ℝ) + 1) * 2^(c n) ≤ (n : ℝ) := by
        calc
          _ ≤ L n * L n * 2^(c n) := by gcongr
          _ = (2 : ℝ) ^ (J n + J n + (c n : ℝ)) := by
            unfold J
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num),
              Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) hL0]
          _ ≤ (n : ℝ) := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hn0).mp
            (show J n + J n + ↑(c n) ≤ L n by linarith)
      exact_mod_cast hreal
    intro m hm
    by_cases hmn : m ≤ n
    · exact mms_exists_monotone_of_le n m hn1 hmn
    have hd : m - n ≤ c n := by omega
    have hb : 40 * (m-n+1) * 2^(m-n) ≤ n := by
      refine le_trans ?_ hbig
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right hd _))
        (Nat.pow_le_pow_right (by decide) hd)
    have ha := mms_monotone_of_exponential_surplus n (m-n) hb
    rwa [Nat.add_sub_of_le (by omega : n ≤ m)] at ha
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  filter_upwards [good, ((hs.const_mul_left 2).add ho).bound hε] with n hn he
  obtain ⟨_,hJ,hc⟩ := hn
  refine le_trans ?_ he
  change ‖(n : ℝ) + L n - ↑(n + c n)‖ ≤ ‖2 * J n + 1‖
  have hfloor : L n - 2 * J n < (c n : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [Nat.cast_add,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by linarith :
    0 ≤ (n : ℝ) + L n - (n + (c n : ℝ)))]
  exact le_trans (by linarith) (le_abs_self _)

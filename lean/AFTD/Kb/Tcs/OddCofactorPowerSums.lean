import AFTD.Prelude

/-!
# odd_cofactor_power_sums

Topic: graphs   Node: 304bf4a5dc23

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. The normalized model tests the cofactor demands of two prime groups at every scale.

For any real s > 1 let Z sum (1/(k+1))^s and O sum (2/(2k+1))^s over k starting at zero. Both series converge, O + Z = 2^s Z and O ≤ 2^s + Z.
-/

theorem odd_cofactor_power_sums {s : ℝ} (hs : 1 < s) :
    ∃ Z O : ℝ, HasSum (fun k : ℕ => (1/((k:ℝ)+1))^s) Z ∧
      HasSum (fun k : ℕ => (2/(2*(k:ℝ)+1))^s) O ∧
      O + Z = (2:ℝ)^s * Z ∧ O ≤ (2:ℝ)^s + Z := by
  let u (k : ℕ) := (1/((k:ℝ)+1))^s
  let v (k : ℕ) := (2/(2*(k:ℝ)+1))^s
  let w (k : ℕ) := (2:ℝ)^s * u k
  have hu : Summable u := by
    have h := (Real.summable_one_div_nat_rpow.mpr hs).comp_injective Nat.succ_injective
    refine h.congr ?_
    intro k
    simp only [u,Function.comp_apply,Nat.cast_succ]
    rw [Real.div_rpow (by norm_num : (0:ℝ) ≤ 1) (by positivity),Real.one_rpow]
  have hw (k : ℕ) : w k = (2/((k:ℝ)+1))^s := by
    dsimp [w,u]
    rw [← Real.mul_rpow (by norm_num) (by positivity), ← mul_div_assoc, mul_one]
  have hwe (k : ℕ) : w (2*k) = v k := by rw [hw]; simp [v]
  have hwo (k : ℕ) : w (2*k+1) = u k := by
    rw [hw]
    dsimp [u]
    congr 1
    push_cast
    field_simp
    ring
  have sw : HasSum w ((2:ℝ)^s * ∑' k, u k) := hu.hasSum.mul_left _
  have hv : Summable v := by
    have h := sw.summable.comp_injective (show Function.Injective (fun k : ℕ => 2*k) by
      intro x y h; dsimp at h; omega)
    simpa only [Function.comp_def,hwe] using h
  refine ⟨_,_,hu.hasSum,hv.hasSum,?_,?_⟩
  · have h1 : HasSum (fun k => w (2*k)) (∑' k, v k) := by simpa only [hwe] using hv.hasSum
    have h2 : HasSum (fun k => w (2*k+1)) (∑' k, u k) := by simpa only [hwo] using hu.hasSum
    exact (h1.even_add_odd h2).unique sw
  have comp (k : ℕ) : v (k+1) ≤ u k := by
    dsimp only [u,v]
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h := hasSum_le comp ((summable_nat_add_iff 1).mpr hv).hasSum hu.hasSum
  have he := hv.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one,show v 0 = (2:ℝ)^s by simp [v]] at he
  linarith only [h,he]

import AFTD.Prelude

/-!
# calibration_grid_mixture

Topic: online_algorithms   Node: 4b9921d0cdf5

Provenance: helper lemma. Helper for OP-3720, arXiv:2612.20611 Sections 3 and 6 and Appendix A. Rational local mixtures for controlling interval products, experiment 66913.

Let N be a positive natural number and let rational D(i) have absolute value at most B for all i from zero through N. There are neighboring or identical indices i ≤ j ≤ i+1 on this grid and a mixing probability k/N, with k an integer between zero and N, such that for every rational y in [0,1], mixing D(i)(y−i/N) and D(j)(y−j/N) with probabilities k/N and 1−k/N gives at most 3B/N. This allows a power-of-two denominator for a local randomized response without knowing the outcome.
-/

theorem calibration_grid_mixture (N : ℕ) (hN : 0 < N) (D : ℕ → ℚ)
    (B : ℚ) (hB : ∀ i ≤ N, |D i| ≤ B) :
    ∃ i j k : ℕ, i ≤ j ∧ j ≤ i+1 ∧ j ≤ N ∧ k ≤ N ∧
      ∀ y : ℚ, 0 ≤ y → y ≤ 1 →
        ((k : ℚ) * D i * (y - i / (N : ℚ)) +
        ((N : ℚ) - k) * D j * (y - j / (N : ℚ))) / N ≤ 3 * B / N := by
  have n : (0 : ℚ) < N := by exact_mod_cast hN
  have hb : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le _))
  by_cases l : D 0 ≤ 0
  · refine ⟨0,0,0,le_rfl,by omega,by omega,by omega,?_⟩
    intro y hy _
    simp only [Nat.cast_zero, zero_mul, zero_div, sub_zero, zero_add]
    apply div_le_div_of_nonneg_right _ n.le
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos n.le l) hy)
      (by positivity)
  by_cases r : 0 ≤ D N
  · refine ⟨N,N,N,le_rfl,by omega,le_rfl,le_rfl,?_⟩
    intro y _ hy
    rw [sub_self,zero_mul,zero_mul,add_zero,div_self n.ne']
    exact div_le_div_of_nonneg_right ((mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg n.le r) (sub_nonpos.mpr hy)).trans (by positivity)) n.le
  have ex : ∃ j, D j ≤ 0 := ⟨N, (lt_of_not_ge r).le⟩
  let j := Nat.find ex
  have sj : D j ≤ 0 := Nat.find_spec ex
  have jn : j ≤ N := Nat.find_min' ex (lt_of_not_ge r).le
  have jp : 0 < j := Nat.pos_of_ne_zero (fun e => l (e ▸ sj))
  let i := j-1
  have ij : j = i+1 := by unfold i; omega
  have si : 0 < D i := lt_of_not_ge (Nat.find_min ex (show i < j by omega))
  have s : 0 < D i - D j := by linarith
  let a := (N : ℚ) * (-D j) / (D i - D j)
  have ha : 0 ≤ a := div_nonneg (mul_nonneg n.le (neg_nonneg.mpr sj)) s.le
  have an : a ≤ N := by
    apply (div_le_iff₀ s).mpr
    exact mul_le_mul_of_nonneg_left (by linarith) n.le
  let k := ⌊a⌋₊
  have ka : (k : ℚ) ≤ a := Nat.floor_le ha
  have kn : (k : ℚ) ≤ N := ka.trans an
  have v := (le_div_iff₀ s).mp ka
  have u := (div_lt_iff₀ s).mp (Nat.lt_floor_add_one a)
  let R := (k : ℚ) * D i + ((N : ℚ) - k) * D j
  have br : -2*B ≤ R := by
    have h := (abs_le.mp (hB i (by omega))).2
    have g := (abs_le.mp (hB j jn)).1
    unfold R
    linarith
  have nr : R ≤ 0 := by unfold R; linarith
  refine ⟨i,j,k,by omega,by omega,jn,by exact_mod_cast kn,?_⟩
  intro y hy _
  apply div_le_div_of_nonneg_right _ n.le
  have sjn : (j : ℚ) / N ≤ 1 := (div_le_one n).mpr (by exact_mod_cast jn)
  have diff : (j : ℚ) - i = 1 := by rw [ij, Nat.cast_add, Nat.cast_one]; ring
  have h1 : R * (y - (j : ℚ)/N) ≤ R * (-1) :=
    mul_le_mul_of_nonpos_left (by linarith) nr
  have h2 : (k : ℚ) * D i / N ≤ B := by
    apply (div_le_iff₀ n).mpr
    rw [mul_comm B]
    exact mul_le_mul kn (abs_le.mp (hB i (by omega))).2 si.le n.le
  calc
    _ = R * (y - (j : ℚ)/N) + (k : ℚ) * D i / N := by
      unfold R
      linear_combination (k : ℚ) * D i / N * diff
    _ ≤ _ := by linarith

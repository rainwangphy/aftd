import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeRoundingPower

/-!
# odd_prime_multiples_power_bound

Topic: graphs   Node: 58947711c139

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Bound the cost of all odd multiples by a multiplicative weight.

Let n ≥ 32 and d ≥ 1 be integers. The number of odd positive multiples of d below 2n is at most n times d to the power log(2)/log(2n) − 1.
-/

theorem odd_prime_multiples_power_bound {n d : ℕ} (hn : 32 ≤ n) (hd : 0 < d) :
    ((Finset.univ.filter fun i : Fin n => d ∣ 2*i.val+1).card : ℝ) ≤
      (n:ℝ) * (d:ℝ) ^ (Real.log 2 / Real.log (2*n) - 1) := by
  let A := Finset.univ.filter fun i : Fin n => d ∣ 2*i.val+1
  by_cases ha : A.Nonempty
  swap
  · change (A.card:ℝ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp ha,Finset.card_empty,Nat.cast_zero]
    positivity
  by_cases he : d = 1
  · subst d
    simp
  obtain ⟨y,hy⟩ := ha
  have hdn : d ≤ 2*n := le_trans (Nat.le_of_dvd (Nat.succ_pos _) (Finset.mem_filter.mp hy).2)
    (by omega)
  have cnt : A.card ≤ (2*n+d)/(2*d) := by
    let f (i : Fin n) := (2*i.val+1)/d/2
    have hf (i : Fin n) (hi : i ∈ A) : 2*i.val+1 = d*(2*f i+1) := by
      obtain ⟨c,hc⟩ := (Finset.mem_filter.mp hi).2
      have ho : Odd (d*c) := ⟨i.val,hc.symm⟩
      obtain ⟨k,hk⟩ := (Nat.odd_mul.mp ho).2
      unfold f
      rw [hc,Nat.mul_div_cancel_left _ hd,hk]
      congr 1
      omega
    rw [← Finset.card_range ((2*n+d)/(2*d))]
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      apply Finset.mem_range.mpr
      apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*d)).mpr
      calc
        (f i + 1)*(2*d) = d*(2*f i+1)+d := by ring
        _ ≤ _ := by rw [← hf i hi]; omega
    intro i hi j hj heq
    have hi' := hf i hi
    rw [heq,← hf j hj] at hi'
    exact Fin.ext (by omega)
  have lim : (A.card:ℝ) * (2*d) ≤ 2*n+d := by
    exact_mod_cast (Nat.le_div_iff_mul_le (by omega : 0 < 2*d)).mp cnt
  have x0 : (0:ℝ) < 2*n := by positivity
  have hd' : (0:ℝ) < d := by positivity
  have h := odd_prime_rounding_power (x:=2*(n:ℝ)) (d:=d)
    (by exact_mod_cast (show 64 ≤ 2*n by omega)) (by exact_mod_cast (show 2 ≤ d by omega))
    (by exact_mod_cast hdn)
  rw [Real.rpow_sub hd',Real.rpow_one,← mul_div_assoc,le_div_iff₀ hd']
  change (A.card:ℝ) * d ≤ _
  have z := mul_le_mul_of_nonneg_left h x0.le
  rw [mul_add,mul_div_cancel₀ _ x0.ne'] at z
  linarith only [lim,z]

import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeRoundMultiples

/-!
# odd_prime_point_rounding

Topic: graphs   Node: a3c4c9d2fa33

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. The normalized model tests the cofactor demands of two prime groups at every scale.

Let x,y be vectors of length b with all real entries in [0,1], each with sum at least one. There is a positive natural m and a b by b matrix of naturals k totaling at least m. For each positive entry, 2 kᵢⱼ − 1 + 1/4 < 2 m xᵢ yⱼ and both m xᵢ² and m yⱼ² exceed two.
-/

open Filter in
theorem odd_prime_point_rounding (b : ℕ) (x y : Fin b → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (hy : ∀ i, y i ∈ Set.Icc (0:ℝ) 1)
    (sx : 1 ≤ ∑ i, x i) (sy : 1 ≤ ∑ i, y i) :
    ∃ m : ℕ, 0 < m ∧ ∃ k : Fin b → Fin b → ℕ,
      m ≤ ∑ i, ∑ j, k i j ∧ ∀ i j, 0 < k i j →
      2*(k i j:ℝ)-1+1/4 < 2*m*x i*y j ∧ 2 < (m:ℝ)*x i^2 ∧ 2 < (m:ℝ)*y j^2 := by
  have big (w : Fin b → ℝ) : ∀ᶠ n : ℕ in atTop,
      ∀ i, 0 < w i → 2 < (n:ℝ) * w i ^ 2 := by
    apply eventually_all.mpr
    intro i
    by_cases hi : 0 < w i
    · obtain ⟨N,hN⟩ := exists_nat_gt (2 / w i ^ 2)
      filter_upwards [eventually_ge_atTop N] with n hn _
      exact (div_lt_iff₀ (by positivity : 0 < w i ^ 2)).mp
        (hN.trans_le (by exact_mod_cast hn))
    exact Eventually.of_forall (fun _ h => False.elim (hi h))
  obtain ⟨L,hL⟩ := eventually_atTop.1 (((big x).and (big y)).and (eventually_ge_atTop 1))
  let D := b*b+4
  have hD : 4 ≤ (D : ℝ) := by unfold D; push_cast; linarith [mul_self_nonneg (b:ℝ)]
  obtain ⟨m,hm,k,hk⟩ := odd_prime_round_multiples b L D (hL L le_rfl).2
    (by unfold D; omega) (fun i j => x i * y j)
    (fun i j => mul_nonneg (hx i).1 (hy j).1)
  refine ⟨m,(hL _ hm).2,k,?_,?_⟩
  · have hi : ∑ i, ∑ j, (D:ℝ)*(m*(x i*y j)) ≤
        ∑ i, ∑ j, ((D:ℝ)*k i j+1) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      linarith only [(abs_lt.mp (hk i j)).2]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hi
    have ht : (D:ℝ) * m ≤ (D:ℝ)*(m*((∑ i, x i)*(∑ j, y j))) := by
      exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le sx sy)
        |> fun h => h.trans_eq (mul_assoc ..)
    rw [← Finset.sum_mul] at hi
    have htot := ht.trans hi
    by_contra hlt
    have hv : (∑ i, ∑ j, (k i j:ℝ)) + 1 ≤ m := by
      exact_mod_cast (show (∑ i, ∑ j, k i j) + 1 ≤ m by omega)
    have hd : (b:ℝ)*b < D := by unfold D; push_cast; linarith
    linarith only [htot,hd,mul_le_mul_of_nonneg_left hv (show 0 ≤ (D:ℝ) by positivity)]
  · intro i j hij
    have hb : (1:ℝ) ≤ (k i j:ℝ) := by exact_mod_cast (show 1 ≤ k i j from hij)
    have hv : (k i j:ℝ) - m*(x i*y j) < 1/4 := by
      by_contra! hn
      linarith only [(abs_lt.mp (hk i j)).1,
        mul_le_mul_of_nonneg_left hn (show 0 ≤ (D:ℝ) by positivity), hD]
    have hx' : 0 < x i := (hx i).1.lt_of_ne (by intro h; rw [← h] at hv; linarith)
    have hy' : 0 < y j := (hy j).1.lt_of_ne (by intro h; rw [← h] at hv; linarith)
    exact ⟨by linarith only [hv],(hL _ hm).1.1 i hx',(hL _ hm).1.2 j hy'⟩

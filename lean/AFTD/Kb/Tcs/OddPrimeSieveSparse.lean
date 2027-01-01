import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeSieveErrorEventually
import AFTD.Kb.Tcs.FiniteSieveProductGain

/-!
# odd_prime_sieve_sparse

Topic: graphs   Node: c5a7f2182deb

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Comparison of sifted counts for unions of singleton target demands.

For every sufficiently large integer n set L = log(2n). Let k be 1 or 2 and P any finite set of primes coprime to k with p² < 2n and sum of reciprocals at most 1/6. The number of i with 0 ≤ i < n for which no prime in P divides ki+1 lies between n times the product over P of 1−(1+log p/(3L))/p and n times the product over P of 1−(1−log p/(3L))/p, inclusively.
-/

open Finset in
theorem odd_prime_sieve_sparse :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ k.Coprime p ∧ p*p < 2*n) →
      (∑ p ∈ P, 1/(p:ℝ)) ≤ 1/6 →
      let L := Real.log (2*(n:ℝ))
      let F := (((range n).filter fun i => ∀ p ∈ P, ¬ p ∣ k*i+1).card:ℝ)
      n * (∏ p ∈ P, (1-(1+(Real.log p/L)/3)/p)) ≤ F ∧
      F ≤ n * (∏ p ∈ P, (1-(1-(Real.log p/L)/3)/p)) := by
  obtain ⟨N,hN⟩ := odd_prime_sieve_error_eventually
  refine ⟨N,?_⟩
  intro n hn k hk ht P pr sm L F
  obtain ⟨hn2,fs⟩ := hN n hn
  have err := fs k hk ht P pr sm
  have lp : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < 2*n by omega))
  let a := fun p : ℕ => 1/(p:ℝ)
  let u := fun p : ℕ => (1+(Real.log p/L)/3)/p
  let v := fun p : ℕ => (1-(Real.log p/L)/3)/p
  have row (p : ℕ) (hp : p ∈ P) : 0 ≤ v p ∧ v p ≤ a p ∧ a p ≤ u p ∧ u p ≤ 3/2*a p := by
    have pp := (pr p hp).1
    have bd : p ≤ 2*n := (Nat.le_mul_of_pos_right p pp.pos).trans (pr p hp).2.2.le
    have pos : (0:ℝ) < p := by exact_mod_cast pp.pos
    have le : Real.log p ≤ L := Real.log_le_log pos (by exact_mod_cast bd)
    have low := div_nonneg (Real.log_natCast_nonneg p) lp.le
    have high := (div_le_iff₀ lp).mpr (show Real.log p ≤ 1*L by simpa using le)
    unfold u v a
    rw [← mul_div_assoc]
    exact ⟨div_nonneg (by linarith only [high]) pos.le,
      div_le_div_of_nonneg_right (by linarith only [low]) pos.le,
      div_le_div_of_nonneg_right (by linarith only [low]) pos.le,
      div_le_div_of_nonneg_right (by linarith only [high]) pos.le⟩
  have su : (∑ p ∈ P, u p) ≤ 1/4 := by
    refine (sum_le_sum (fun p h => (row p h).2.2.2)).trans ?_
    rw [← mul_sum]
    unfold a
    linarith only [sm]
  have gain₁ := finite_sieve_product_gain P u a (by intros; unfold a; positivity)
    (fun p hp => (row p hp).2.2.1) su
  have gain₂ := finite_sieve_product_gain P a v (fun p hp => (row p hp).1)
    (fun p hp => (row p hp).2.1) (sm.trans (by norm_num))
  let V := ∑ p ∈ P, Real.log p / p
  have first : (∑ p ∈ P, (u p - a p))*L = V/3 := by
    unfold V
    rw [sum_mul,sum_div]
    apply sum_congr rfl
    intro p hp
    have pos : (0:ℝ) < p := by exact_mod_cast (pr p hp).1.pos
    unfold u a
    field_simp
    ring
  have second : (∑ p ∈ P, (a p - v p))*L = V/3 := by
    unfold V
    rw [sum_mul,sum_div]
    apply sum_congr rfl
    intro p hp
    have pos : (0:ℝ) < p := by exact_mod_cast (pr p hp).1.pos
    unfold v a
    field_simp
    ring
  let B := (n:ℝ)*(∏ p ∈ P, (1-a p))
  change |F-B| * L ≤ 1/4*(n:ℝ)*V at err
  rw [← abs_of_pos lp] at err
  rw [← abs_mul,abs_le] at err
  obtain ⟨e₁,e₂⟩ := err
  unfold B at e₁ e₂
  have scale : 0 ≤ (n:ℝ)*L := by positivity
  constructor
  · apply le_of_mul_le_mul_right _ lp
    change (n:ℝ)*(∏ p ∈ P, (1-u p))*L ≤ _
    linarith only [e₁,mul_le_mul_of_nonneg_left gain₁ scale,
      congrArg (fun z : ℝ => (n:ℝ)*z) first]
  · apply le_of_mul_le_mul_right _ lp
    change _ ≤ (n:ℝ)*(∏ p ∈ P, (1-v p))*L
    linarith only [e₂,mul_le_mul_of_nonneg_left gain₂ scale,
      congrArg (fun z : ℝ => (n:ℝ)*z) second]

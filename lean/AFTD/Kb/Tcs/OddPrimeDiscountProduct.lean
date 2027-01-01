import AFTD.Prelude

/-!
# odd_prime_discount_product

Topic: graphs   Node: daafbe136a65

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Counts for unbounded disjoint families in the small-prime assignment.

For an integer H ≥ 2, finite set P of naturals and p in P, the product over q in P of (1−1/max(H,q))/q is at most (1−1/max(H,p)) divided by the product over P. Real division is used throughout, with division by zero defined to be zero.
-/

theorem odd_prime_discount_product (H : ℕ) (hH : 2 ≤ H) (P : Finset ℕ)
    (p : ℕ) (hp : p ∈ P) :
    (∏ q ∈ P, (1 - 1/max (H:ℝ) (q:ℝ))/q) ≤
      (1-1/max (H:ℝ) (p:ℝ))/↑(∏ q ∈ P,q : ℕ) := by
  let c (q : ℕ) := (1-1/max (H:ℝ) (q:ℝ))/q
  have cp (q : ℕ) (_ : q ∈ P) : 0 ≤ c q := by
    have big : 1 ≤ max (H:ℝ) (q:ℝ) :=
      le_trans (by exact_mod_cast (show 1 ≤ H by omega)) (le_max_left _ _)
    exact div_nonneg (sub_nonneg.mpr ((div_le_iff₀ (zero_lt_one.trans_le big)).mpr
      (by rw [one_mul]; exact big))) (Nat.cast_nonneg _)
  have cb (q : ℕ) (_ : q ∈ P) : c q ≤ 1/(q:ℝ) :=
    div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (Nat.cast_nonneg _)
  change (∏ q ∈ P, c q) ≤ _
  rw [← P.prod_erase_mul c hp]
  refine le_trans (mul_le_mul_of_nonneg_right (Finset.prod_le_prod
    (fun q h => cp _ (Finset.mem_of_mem_erase h))
    (fun q h => cb _ (Finset.mem_of_mem_erase h))) (cp p hp)) ?_
  dsimp only [c]
  rw [Finset.prod_div_distrib,Finset.prod_const_one,div_mul_div_comm,one_mul,
    ← Nat.cast_prod,← Nat.cast_mul,P.prod_erase_mul (fun q => q) hp]

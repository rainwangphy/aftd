import AFTD.Prelude

/-!
# finite_sieve_product_size

Topic: graphs   Node: 5e2982f45230

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Comparison of sifted counts for unions of singleton target demands.

For nonnegative values f on a finite set of naturals with sum at most 1/6, the product of 1+f is at most 6/5.
-/

theorem finite_sieve_product_size (P : Finset ℕ) (f : ℕ → ℝ)
    (lo : ∀ p ∈ P, 0 ≤ f p) (small : (∑ p ∈ P, f p) ≤ 1/6) :
    (∏ p ∈ P, (1+f p)) ≤ 6/5 := by
  have pos (T : Finset ℕ) (sub : T ⊆ P) : 0 ≤ ∏ p ∈ T, (1+f p) :=
    Finset.prod_nonneg fun p hp => add_nonneg zero_le_one (lo p (sub hp))
  have bound (T : Finset ℕ) (sub : T ⊆ P) :
      (1 - (∑ p ∈ T, f p))*(∏ p ∈ T, (1+f p)) ≤ 1 := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T h ih =>
      have hp := lo p (sub (Finset.mem_insert_self p T))
      have st : T ⊆ P := fun _ ht => sub (Finset.mem_insert_of_mem ht)
      have ss : 0 ≤ ∑ q ∈ T, f q := Finset.sum_nonneg fun q hq => lo q (st hq)
      rw [Finset.sum_insert h,Finset.prod_insert h]
      linarith only [ih st,mul_nonneg (mul_nonneg hp (add_nonneg hp ss)) (pos T st)]
  have self := Finset.Subset.refl P
  have scaled := mul_le_mul_of_nonneg_right small (pos P self)
  linarith only [scaled,bound P self]

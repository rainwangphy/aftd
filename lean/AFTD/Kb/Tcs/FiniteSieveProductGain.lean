import AFTD.Prelude

/-!
# finite_sieve_product_gain

Topic: graphs   Node: 087d9cb78c3f

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Comparison of sifted counts for unions of singleton target demands.

For real functions v ≤ u nonnegative on a finite set P of naturals with ∑ u ≤ 1/4, the product of 1−v exceeds or equals the product of 1−u plus 3/4 times the sum of u−v.
-/

theorem finite_sieve_product_gain (P : Finset ℕ) (u v : ℕ → ℝ)
    (lo : ∀ p ∈ P, 0 ≤ v p) (le : ∀ p ∈ P, v p ≤ u p)
    (small : (∑ p ∈ P, u p) ≤ 1/4) :
    (3/4:ℝ)*(∑ p ∈ P, (u p - v p)) + (∏ p ∈ P, (1-u p)) ≤ ∏ p ∈ P, (1-v p) := by
  have pos (p : ℕ) (hp : p ∈ P) : 0 ≤ u p := (lo p hp).trans (le p hp)
  have ub (p : ℕ) (hp : p ∈ P) : u p ≤ 1 :=
    (Finset.single_le_sum (s := P) (f := u) pos hp).trans (small.trans (by norm_num))
  have gap (T : Finset ℕ) (sub : T ⊆ P) : 0 ≤ ∑ p ∈ T, (u p - v p) :=
    Finset.sum_nonneg fun p hp => sub_nonneg.mpr (le p (sub hp))
  have lower (T : Finset ℕ) (sub : T ⊆ P) :
      1 - (∑ p ∈ T, u p) ≤ ∏ p ∈ T, (1-v p) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T h ih =>
      have hp := sub (Finset.mem_insert_self p T)
      have st : T ⊆ P := fun _ ht => sub (Finset.mem_insert_of_mem ht)
      have ss : 0 ≤ ∑ q ∈ T, u q := Finset.sum_nonneg fun q hq => pos q (st hq)
      have step := mul_le_mul_of_nonneg_left (ih st)
        (sub_nonneg.mpr ((le p hp).trans (ub p hp)))
      rw [Finset.sum_insert h,Finset.prod_insert h]
      linarith only [step,le p hp,mul_nonneg (lo p hp) ss]
  have bound (T : Finset ℕ) (sub : T ⊆ P) :
      (1 - (∑ p ∈ T, u p))*(∑ p ∈ T, (u p - v p)) + (∏ p ∈ T, (1-u p)) ≤
        ∏ p ∈ T, (1-v p) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T h ih =>
      have hp := sub (Finset.mem_insert_self p T)
      have st : T ⊆ P := fun _ ht => sub (Finset.mem_insert_of_mem ht)
      have ss : 0 ≤ ∑ q ∈ T, u q := Finset.sum_nonneg fun q hq => pos q (st hq)
      have d := sub_nonneg.mpr (le p hp)
      have old := mul_le_mul_of_nonneg_left (ih st) (sub_nonneg.mpr (ub p hp))
      have fresh := mul_le_mul_of_nonneg_left (lower T st) d
      rw [Finset.sum_insert h,Finset.sum_insert h,Finset.prod_insert h,Finset.prod_insert h]
      linarith only [old,fresh,mul_nonneg d (pos p hp),
        mul_nonneg (mul_nonneg (pos p hp) ss) (gap T st)]
  have self := Finset.Subset.refl P
  have scaled := mul_le_mul_of_nonneg_right small (gap P self)
  linarith only [scaled,bound P self]

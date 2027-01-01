import AFTD.Prelude
import AFTD.Kb.Tcs.BoundedPrimeSupportCardPow

/-!
# prime_support_fiber_budget

Topic: graphs   Node: ac017c7b9c59

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. Transfer from odd labels to initial labels by divisibility.

Let k,b,K,N,d be naturals with positive k and d and k^(bk) ≤ K. Suppose a finite family S of distinct positive integers at most N has all its prime factors in a set P of size at most b times the number of distinct prime factors of d. Then |S|^k ≤ N K^K d.
-/

theorem prime_support_fiber_budget (S P : Finset ℕ) {N d k b K : ℕ}
    (hk : 0 < k) (hd : 0 < d) (hK : k^(b*k) ≤ K)
    (hs : ∀ x ∈ S, 0 < x ∧ x ≤ N ∧ x.primeFactors ⊆ P)
    (hp : P.card ≤ b * d.primeFactors.card) :
    S.card ^ k ≤ N * (K ^ K * d) := by
  have hkK : 1 ≤ K := (show 0 < k^(b*k) by positivity).trans_le hK
  let U := d.primeFactors.filter fun p => p < K
  let V := d.primeFactors.filter fun p => ¬p < K
  have hu : U.card ≤ K := by
    rw [← Finset.card_range K]
    apply Finset.card_le_card
    intro p h
    exact Finset.mem_range.mpr (Finset.mem_filter.mp h).2
  have hv : K ^ V.card ≤ d := by
    have hdiv : (∏ p ∈ V, p) ∣ d :=
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd d)
    calc
      K ^ V.card = ∏ _p ∈ V, K := by simp
      _ ≤ ∏ p ∈ V, p := Finset.prod_le_prod' fun p h =>
        le_of_not_gt (Finset.mem_filter.mp h).2
      _ ≤ d := Nat.le_of_dvd hd hdiv
  have hf : U.card + V.card = d.primeFactors.card :=
    Finset.card_filter_add_card_filter_not (fun p : ℕ => p < K)
  refine (bounded_prime_support_card_pow S P hk hs).trans (Nat.mul_le_mul_left _ ?_)
  calc
    (k ^ P.card) ^ k ≤ (k ^ (b*d.primeFactors.card)) ^ k :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_right hk hp) _
    _ = (k ^ (b*k)) ^ d.primeFactors.card := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    _ ≤ K ^ d.primeFactors.card := Nat.pow_le_pow_left hK _
    _ = K ^ U.card * K ^ V.card := by rw [← pow_add, hf]
    _ ≤ K ^ K * d := Nat.mul_le_mul (Nat.pow_le_pow_right hkK hu) hv

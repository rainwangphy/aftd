import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeSparseSum

/-!
# odd_prime_mass_bound

Topic: graphs   Node: 9cd3ba9ed830

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. The normalized model tests the cofactor demands of two prime groups at every scale.

Take a finite set P of primes, naturals b,L, a positive real ε and real weights m on naturals bounded above by b on P. Whenever L < p < q in P both have weight at least 1−ε, assume 2p < q. Then the sum over t in P of m(t)/t is at most (1−ε) times the sum over t in P of 1/t, plus (b+ε)(L+3).
-/

open Finset in
theorem odd_prime_mass_bound (P : Finset ℕ) (pr : ∀ t ∈ P, Nat.Prime t)
    (b L : ℕ) (ε : ℝ) (he : 0 < ε) (m : ℕ → ℝ)
    (hm : ∀ t ∈ P, m t ≤ b)
    (gap : ∀ p ∈ P, ∀ q ∈ P, L < p → p < q →
      1 - ε ≤ m p → 1 - ε ≤ m q → 2 * p < q) :
    (∑ t ∈ P, m t * (1 / (t : ℝ))) ≤
      (1 - ε) * (∑ t ∈ P, (1 : ℝ) / t) + (b + ε) * ((L : ℝ) + 1 + 2) := by
  classical
  let w : ℕ → ℝ := fun t => 1 / (t : ℝ)
  let exceptional := fun t : ℕ => t ≤ L ∨ 1 - ε ≤ m t
  let E := P.filter exceptional
  have hP : ∀ t ∈ E, t ∈ P := fun _ ht => (mem_filter.mp ht).1
  have hsmall : (∑ t ∈ E.filter (fun t => t ≤ L), w t) ≤ (L : ℝ) + 1 := by
    have hsub : E.filter (fun t => t ≤ L) ⊆ range (L + 1) := by
      intro t ht
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ht).2)
    calc
      _ ≤ ∑ _t ∈ E.filter (fun t => t ≤ L), (1 : ℝ) := by
        refine sum_le_sum fun t ht => ?_
        have ht1 : 1 ≤ (t : ℝ) := by
          exact_mod_cast (pr t (hP t (mem_filter.mp ht).1)).one_lt.le
        exact div_le_self (by norm_num) ht1
      _ = ((E.filter (fun t => t ≤ L)).card : ℝ) := by simp
      _ ≤ (L : ℝ) + 1 := by
        have hc := card_le_card hsub
        rw [card_range] at hc
        exact_mod_cast hc
  let G := E.filter (fun t => ¬ t ≤ L)
  have hG (t : ℕ) (ht : t ∈ G) : t ∈ P ∧ L < t ∧ 1 - ε ≤ m t := by
    obtain ⟨hE, hL⟩ := mem_filter.mp ht
    have hex : t ≤ L ∨ 1 - ε ≤ m t := (mem_filter.mp hE).2
    exact ⟨hP t hE, lt_of_not_ge hL, hex.resolve_left hL⟩
  have hlarge : (∑ t ∈ G, w t) ≤ 2 := by
    have hg : ∀ p ∈ G, ∀ q ∈ G, p < q → 2 * p < q := by
      intro p hp q hq hpq
      obtain ⟨hpP, hLp, hmp⟩ := hG p hp
      obtain ⟨hqP, _, hmq⟩ := hG q hq
      exact gap p hpP q hqP hLp hpq hmp hmq
    have h1 : ∀ p ∈ G, 1 ≤ p := fun p hp => (pr p (hG p hp).1).pos
    simpa only [w, Nat.cast_one, div_one] using odd_prime_sparse_sum G hg 1 (by decide) h1
  have hE : (∑ t ∈ E, w t) ≤ (L : ℝ) + 1 + 2 := by
    rw [← sum_filter_add_sum_filter_not E (fun t => t ≤ L) w]
    exact add_le_add hsmall hlarge
  calc
    _ ≤ (1 - ε) * (∑ t ∈ P, w t) + (b + ε) * (∑ t ∈ E, w t) := by
      unfold E
      rw [sum_filter exceptional w, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun t ht => ?_
      have hw : 0 ≤ w t := by dsimp [w]; positivity
      by_cases hx : exceptional t
      · rw [if_pos hx, ← add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith only [hm t ht]) hw
      · rw [if_neg hx, mul_zero, add_zero]
        have hlt : m t < 1 - ε := lt_of_not_ge (fun h => hx (Or.inr h))
        exact mul_le_mul_of_nonneg_right hlt.le hw
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hE (by positivity))

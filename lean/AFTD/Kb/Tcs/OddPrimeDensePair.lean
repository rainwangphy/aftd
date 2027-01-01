import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeMassBound

/-!
# odd_prime_dense_pair

Topic: graphs   Node: 74971f912312

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. The normalized model tests the cofactor demands of two prime groups at every scale.

For natural b,L and positive real ε take a map a on the naturals sending each odd prime r to a prime at most r, with at most b odd primes taking each value. There are primes L < p < q ≤ 2p such that for each t in {p,q} some finite set of odd primes r mapping to t has sum of t/r at least 1−ε.
-/

open Finset in
theorem odd_prime_dense_pair (b L : ℕ) (ε : ℝ) (he : 0 < ε) (a : ℕ → ℕ)
    (ha : ∀ r : ℕ, r.Prime → 2 < r → (a r).Prime ∧ a r ≤ r)
    (hb : ∀ p : ℕ, ∀ R : Finset ℕ,
      (∀ r ∈ R, r.Prime ∧ 2 < r ∧ a r = p) → R.card ≤ b) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ L < p ∧ p < q ∧ q ≤ 2 * p ∧
      ∀ t ∈ ({p, q} : Finset ℕ), ∃ R : Finset ℕ,
        (∀ r ∈ R, r.Prime ∧ 2 < r ∧ a r = t) ∧ 1 - ε ≤ ∑ r ∈ R, (t : ℝ) / r := by
  classical
  by_contra no
  let C := ((b + ε) * ((L : ℝ) + 1 + 2) + 1) / ε
  have bound (N : ℕ) : (∑ t ∈ (range N).filter Nat.Prime, (1 : ℝ) / t) ≤ C := by
    let P := (range N).filter Nat.Prime
    let O := P.filter (fun r => 2 < r)
    let R := fun t : ℕ => O.filter (fun r => a r = t)
    let m := fun t : ℕ => ∑ r ∈ R t, (t : ℝ) / r
    have pr (t : ℕ) (ht : t ∈ P) : t.Prime := (mem_filter.mp ht).2
    have hR (t : ℕ) : ∀ r ∈ R t, r.Prime ∧ 2 < r ∧ a r = t := by
      intro r hr
      obtain ⟨ho, heq⟩ := mem_filter.mp hr
      obtain ⟨hp, hgt⟩ := mem_filter.mp ho
      exact ⟨pr r hp, hgt, heq⟩
    have hm (t : ℕ) (_ht : t ∈ P) : m t ≤ b := by
      calc
        _ ≤ ∑ _r ∈ R t, (1 : ℝ) := by
          refine sum_le_sum fun r hr => ?_
          obtain ⟨hrp, hr2, heq⟩ := hR t r hr
          have htr : t ≤ r := heq ▸ (ha r hrp hr2).2
          have hr0 : 0 < (r : ℝ) := by exact_mod_cast hrp.pos
          exact (div_le_one hr0).mpr (by exact_mod_cast htr)
        _ = ((R t).card : ℝ) := by simp
        _ ≤ (b : ℝ) := by exact_mod_cast hb t (R t) (hR t)
    have gap : ∀ p ∈ P, ∀ q ∈ P, L < p → p < q →
        1 - ε ≤ m p → 1 - ε ≤ m q → 2 * p < q := by
      intro p hp q hq hLp hpq hmp hmq
      apply lt_of_not_ge
      intro hclose
      apply no
      refine ⟨p, q, pr p hp, pr q hq, hLp, hpq, hclose, ?_⟩
      intro t ht
      refine ⟨R t, hR t, ?_⟩
      change 1 - ε ≤ m t
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact hmp
      · exact hmq
    have hmap (r : ℕ) (hr : r ∈ O) : a r ∈ P := by
      obtain ⟨hp, hgt⟩ := mem_filter.mp hr
      obtain ⟨hap, hle⟩ := ha r (pr r hp) hgt
      exact mem_filter.mpr ⟨mem_range.mpr (hle.trans_lt (mem_range.mp (mem_filter.mp hp).1)), hap⟩
    have hmass : (∑ t ∈ P, m t * (1 / (t : ℝ))) = ∑ r ∈ O, (1 : ℝ) / r := by
      refine Eq.trans ?_ (sum_fiberwise_of_maps_to hmap (fun r => (1 : ℝ) / r))
      refine sum_congr rfl fun t ht => ?_
      dsimp only [m]
      rw [sum_mul]
      refine sum_congr rfl fun r hr => ?_
      have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (pr t ht).ne_zero
      have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (hR t r hr).1.ne_zero
      field_simp
    have hrest : (∑ r ∈ P.filter (fun r => ¬ 2 < r), (1 : ℝ) / r) ≤ 1 := by
      have sub : P.filter (fun r => ¬ 2 < r) ⊆ ({2} : Finset ℕ) := by
        intro r hr
        obtain ⟨hp, hle⟩ := mem_filter.mp hr
        exact mem_singleton.mpr (le_antisymm (le_of_not_gt hle) (pr r hp).two_le)
      calc
        _ ≤ ∑ r ∈ ({2} : Finset ℕ), (1 : ℝ) / r :=
          sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
        _ ≤ 1 := by norm_num
    have hlower : (∑ t ∈ P, (1 : ℝ) / t) ≤ (∑ r ∈ O, (1 : ℝ) / r) + 1 := by
      rw [← sum_filter_add_sum_filter_not P (fun r => 2 < r) (fun r => (1 : ℝ) / r)]
      exact add_le_add le_rfl hrest
    have hupper := odd_prime_mass_bound P pr b L ε he m hm gap
    rw [hmass] at hupper
    change (∑ t ∈ P, (1 : ℝ) / t) ≤ ((b + ε) * ((L : ℝ) + 1 + 2) + 1) / ε
    apply (le_div_iff₀ he).mpr
    linarith only [hlower, hupper]
  apply not_summable_one_div_on_primes
  refine summable_of_sum_range_le (c := C) ?_ ?_
  · intro n
    exact Set.indicator_nonneg (fun _ _ => by positivity) n
  · intro N
    simpa only [Set.indicator_apply, Set.mem_ofPred_eq, sum_filter] using bound N

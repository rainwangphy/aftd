import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeSieveGroupCost
import AFTD.Kb.Tcs.FiniteUnionComplementProduct

/-!
# odd_prime_sieve_product

Topic: graphs   Node: b661de30cff4

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Comparison of sifted counts for unions of singleton target demands.

Set L = log(2n). Suppose a sends a finite set S of positive integers r with r² < 2n to primes p ≤ r, with the sum of r^(log(2)/L−1) in each group at most 1/p. For P a subset of the image, the product over P of 1−(1−log p/(3L))/p is at most the product of 1−(1+log r/(3L))/r over those r in S sent into P.
-/

theorem odd_prime_sieve_product {n : ℕ} (S : Finset ℕ) (a : ℕ → ℕ)
    (pr : ∀ r ∈ S, (a r).Prime ∧ a r ≤ r ∧ r*r < 2*n)
    (cap : ∀ p ∈ S.image a, (∑ r ∈ S.filter (fun r => a r=p),
      (r:ℝ)^(Real.log 2 / Real.log (2*n) - 1)) ≤ 1/(p:ℝ))
    (P : Finset ℕ) (sub : P ⊆ S.image a) :
    let L := Real.log (2*(n:ℝ))
    (∏ p ∈ P, (1-(1-(Real.log p / L)/3)/p)) ≤
      ∏ r ∈ S.filter (fun r => a r ∈ P), (1-(1+(Real.log r / L)/3)/r) := by
  intro L
  let v := fun r : ℕ => (1+(Real.log r/L)/3)/r
  let c := fun p : ℕ => (1-(Real.log p/L)/3)/p
  let w := fun r : ℕ => (r:ℝ)^(Real.log 2/L-1)
  let G := fun p => S.filter fun r => a r=p
  have ge : 0 ≤ L := by
    by_cases h : n = 0
    · simp [L,h]
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*n by omega))
  have nn (r : ℕ) : 0 ≤ v r := by
    have h := Real.log_natCast_nonneg r
    unfold v
    positivity
  have group (p : ℕ) (hp : p ∈ P) : 0 ≤ 1-(Real.log p/L)/3 ∧ c p ≤ 1 := by
    obtain ⟨r,hr,ar⟩ := Finset.mem_image.mp (sub hp)
    obtain ⟨pp,le,sq⟩ := pr r hr
    subst p
    have gr : (a r:ℝ) ≤ 2*n := by
      exact_mod_cast le.trans ((Nat.le_mul_of_pos_right r (pp.pos.trans_le le)).trans sq.le)
    have pos : (0:ℝ) < a r := by exact_mod_cast pp.pos
    have up : 1 ≤ (a r:ℝ) := by exact_mod_cast pp.one_lt.le
    have sm : Real.log (a r) ≤ L := Real.log_le_log pos gr
    have low := Real.log_natCast_nonneg (a r)
    have high := div_le_one_of_le₀ sm ge
    refine ⟨by linarith only [high],(div_le_iff₀ pos).mpr ?_⟩
    linarith only [up,div_nonneg low ge]
  have total (p : ℕ) (hp : p ∈ P) : (∑ r ∈ G p, v r) ≤ c p := by
    let b := 1-(Real.log p/L)/3
    calc
      _ ≤ ∑ r ∈ G p, b*w r := by
        apply Finset.sum_le_sum
        intro r hr
        obtain ⟨hs,ar⟩ := Finset.mem_filter.mp hr
        subst p
        exact odd_prime_sieve_group_cost (pr _ hs).1 (pr _ hs).2.1 (pr _ hs).2.2
      _ ≤ b*(1/(p:ℝ)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (cap p (sub hp)) (group p hp).1
      _ = _ := by rw [mul_one_div]
  have eq : P.biUnion G = S.filter fun r => a r ∈ P := by
    ext r
    simp [G,and_comm]
  have result := finite_union_complement_product P G v c nn (fun p hp => (group p hp).2) total
  rw [eq] at result
  exact result

import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeWeightReserveEventually
import AFTD.Kb.Tcs.FiniteWeightReservePacking
import AFTD.Kb.Tcs.OddPrimePowerPrincipalCuts

/-!
# odd_prime_principal_prefix_eventually

Topic: graphs   Node: 3787b26e6193

Provenance: original. Related work: OP-4714, arXiv:2208.08488 Conjecture 25. An order-dependent assignment handling every principal upward family of small prime requirements.

For every sufficiently large natural n, let S be the odd primes r with r² < 2n. There is a map a from naturals to naturals taking S to primes p with 2p² ≤ n. For each p in a(S), the sum of r^(log(2)/log(2n) − 1) over r in S mapping to p is at most 1/p. For every finite subset P of a(S), the number of i in Fin n such that 2i+1 has a divisor in S mapped to each p in P is at most floor(n divided by the product of P).
-/

theorem odd_prime_principal_prefix_eventually :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let S := (Finset.range (2*n)).filter fun r => r.Prime ∧ 2 < r ∧ r*r < 2*n
      ∃ a : ℕ → ℕ, (∀ r ∈ S, (a r).Prime ∧ 2*(a r)*(a r) ≤ n) ∧
        (∀ p ∈ S.image a, ∑ r ∈ S.filter (fun r => a r = p),
          (r:ℝ) ^ (Real.log 2 / Real.log (2*n) - 1) ≤ 1 / p) ∧
        ∀ P : Finset ℕ, P ⊆ S.image a →
          (Finset.univ.filter fun i : Fin n =>
            ∀ p ∈ P, ∃ r ∈ S, a r = p ∧ r ∣ 2*i.val+1).card ≤ n / ∏ p ∈ P, p := by
  obtain ⟨N,hN⟩ := odd_prime_weight_reserve_eventually
  refine ⟨max 32 N,?_⟩
  intro n hn S
  let J := (Finset.range (2*n)).filter fun p => p.Prime ∧ 2*p*p ≤ n
  let w := fun r : ℕ => (r:ℝ) ^ (Real.log 2 / Real.log (2*n) - 1)
  obtain ⟨a,ha,ca⟩ := finite_weight_reserve_packing S J w (fun p => 1/(p:ℝ))
    (fun r hr => by
      have hp := (Finset.mem_filter.mp hr).2.1.pos
      unfold w
      positivity) (fun p _ => by positivity) (hN n (by omega))
  have ap (r : ℕ) (hr : r ∈ S) : (a r).Prime ∧ 2*(a r)*(a r) ≤ n :=
    (Finset.mem_filter.mp (ha _ hr)).2
  have cap (p : ℕ) (hp : p ∈ S.image a) : (∑ r ∈ S.filter (fun r => a r = p), w r) ≤ 1/(p:ℝ) := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp
    exact ca _ (ha _ hr)
  exact ⟨a,ap,cap,odd_prime_power_principal_cuts (by omega) S a
    (fun r hr => ⟨(Finset.mem_filter.mp hr).2.1,(ap r hr).1⟩) cap⟩

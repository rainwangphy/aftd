import AFTD.Prelude
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuMonicMarkedFactorIdentity
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuPrefixMonicMass
import AFTD.Kb.Tcs.LuLargePrimeMass

/-!
# lu_large_prime_prefix_bound

Topic: graphs   Node: b6e5b3506b0b

Provenance: helper lemma. For OP-3475, arXiv:2612.15984, Conjecture 1. Prime factor counts for the pooled prefix comparison, following lu_layer_growth and the polynomial sieve in lu_edge_divisor_mean.

For finite fields with 2 nonzero and n≥3, let m be floor((n−1)/2). The sum of the prefix root counts on Ep over nonzero K, monic primes p of degree j in (m/2,m], and monic E of degree m−j is bounded above by the top prefix count.
-/

open Polynomial Finset LUPoly LUMark LUGap Classical in
theorem lu_large_prime_prefix_bound {F : Type} [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    {n : ℕ} (hn : 3 ≤ n) (r : ℕ) :
    (∑ K ∈ univ.erase (0:F), ∑ p ∈ bigPrimes F (compressedWidth n),
      ∑ E ∈ mons F (compressedWidth n-p.natDegree), (cutRoots n K r (E*p)).card) ≤
      prefixPool F n r true := by
  rw [← lu_prefix_monic_mass h2 hn]
  apply sum_le_sum
  intro K _
  have h := high_only (fun D => ((cutRoots n K r D).card:ℝ)) (compressedWidth n) (fun _ => Nat.cast_nonneg _)
  unfold monicMass at h
  simpa only [← Nat.cast_sum,Nat.cast_le] using h

import AFTD.Prelude
import AFTD.Kb.Tcs.MinimalPiCovers
import AFTD.Kb.Tcs.HypergraphTau
import AFTD.Kb.Tcs.HypergraphMinimalPiCoversLeChooseMulPow
import AFTD.Kb.Tcs.HypergraphMinimalPiCoversLeOfTauEqSucc

/-!
# hypergraph_minimal_pi_covers_bounds

Topic: combinatorics   Node: d49e9a10ab75

Provenance: formalization of a published result. Source: arXiv:2612.27071 Proposition 1.1

Let $k, p, i$ be natural numbers with $p \le k$. For any $k$-uniform hypergraph $\mathcal{F}$, the number of minimal $(p,i)$-covers satisfies $\phi(\mathcal{F},p,i) \le \binom{k}{p}k^i$, and if $\tau(\mathcal{F}) = i+1$, then the real inequality $\phi(\mathcal{F},p,i) \le \frac{k^i}{p^i}\binom{k}{p}$ holds.
-/

/-- Upper bounds on the number of minimal (p,i)-covers of a k-uniform hypergraph (Proposition 1.1). -/
theorem hypergraph_minimal_pi_covers_bounds
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (k p i : ℕ)
    (hk : p ≤ k) (hunif : ∀ f ∈ F, f.card = k) :
    (minimal_pi_covers F p i).card ≤ Nat.choose k p * k ^ i ∧
    (hypergraph_tau F = i + 1 →
      ((minimal_pi_covers F p i).card : ℝ) ≤ (k ^ i : ℝ) / (p ^ i : ℝ) * (Nat.choose k p : ℝ)) := by
  refine ⟨?_, ?_⟩
  · exact hypergraph_minimal_pi_covers_le_choose_mul_pow F k p i hk hunif
  · intro htau
    exact hypergraph_minimal_pi_covers_le_of_tau_eq_succ F k p i hk hunif htau

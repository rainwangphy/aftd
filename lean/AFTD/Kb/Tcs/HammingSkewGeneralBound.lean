import AFTD.Prelude
import AFTD.Kb.Tcs.HammingThresholdPairingExists
import AFTD.Kb.Tcs.C

/-!
# hamming_skew_general_bound

Topic: combinatorics   Node: 605f84e57131

Provenance: formalization of a published result. Source: https://arxiv.org/abs/2607.17261, Theorem 2.2 (binary specialization)

For any radius r<n, an ordered family of binary word pairs with all diagonal distances greater than r and all earlier-first to later-second distances at most r has at most 2^(r+1) pairs.
-/

namespace HammingRankProof

private theorem rank_bound (K : Type*) [Field K] (s k : ℕ)
    (A C : Fin k → Finset (Fin s) → K)
    (B : LinearMap.BilinForm K (Finset (Fin s) → K))
    (hnz : ∀ i, B (A i) (C i) ≠ 0) (hz : ∀ i j, i < j → B (A i) (C j) = 0) :
    k ≤ 2 ^ s := by
  classical
  have hi : LinearIndependent K A := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    by_contra hne
    let S := Finset.univ.filter (fun x => c x ≠ 0)
    have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩⟩
    let j := S.max' hS
    have hj : c j ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hS)).2
    have hzero := congrArg (B.flip (C j)) hc
    simp only [map_sum, map_smul, map_zero, smul_eq_mul, LinearMap.flip_apply] at hzero
    change (∑ l, c l * B (A l) (C j)) = 0 at hzero
    rw [Finset.sum_eq_single j] at hzero
    · exact (mul_ne_zero hj (hnz j)) hzero
    · intro l _ hlj
      by_cases hlt : l < j
      · rw [hz l j hlt, mul_zero]
      · have hl : c l = 0 := by
          by_contra h
          have hm : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
          exact hlj (le_antisymm (S.le_max' l hm) (le_of_not_gt hlt))
        rw [hl, zero_mul]
    · simp
  simpa [Module.finrank_pi_fintype] using hi.fintype_card_le_finrank

end HammingRankProof

theorem hamming_skew_general_bound {n r k : ℕ} (hn : r < n) (a b : Fin k → Fin n → Bool) (hfar : ∀ i, r + 1 ≤ hammingDist (a i) (b i)) (hskew : ∀ i j, i < j → hammingDist (a i) (b j) ≤ r) : k ≤ 2 ^ (r + 1) := by
  let K := FractionRing (MvPolynomial (Fin n × Fin (r+1)) (ZMod 2))
  obtain ⟨P,B,h⟩ := hamming_threshold_pairing_exists n r
  exact HammingRankProof.rank_bound K (r+1) k (fun i => P (a i)) (fun i => P (b i)) B
    (fun i hz => (Nat.not_le_of_lt (hfar i)) ((h _ _).mp hz))
    (fun i j hij => (h _ _).mpr (hskew i j hij))

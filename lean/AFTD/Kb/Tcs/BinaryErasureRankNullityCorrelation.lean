import AFTD.Prelude
import AFTD.Kb.Tcs.BinaryErasureRank
import AFTD.Kb.Tcs.BinarySubsetMean
import AFTD.Kb.Tcs.BinaryDualWords
import AFTD.Kb.Tcs.BinaryErasureRankNullityProduct
import AFTD.Kb.Tcs.BinaryErasureNullityEnumerator

/-!
# binary_erasure_rank_nullity_correlation

Topic: information   Node: 376a173a567b

Provenance: formalization of a published result. Source: PR-3003, arXiv:2612.27233, Lemma V.9 (Rank and nullity), equation (33). We use the finite-lattice correlation inequality, proving monotonicity of the exponential of nullity by the supported dual-word count.

Let n be any natural number, H a linear subspace of the binary vectors of length n, and p a real number in [0,1]. Take R to be the random subset of Fin n including coordinates independently with probability p, with expectation binary_subset_mean p. Let d(R)=binary_erasure_rank H R be the dimension of the image under restriction to R. Then E[2^d(R)] E[2^(|R|−d(R))] ≤ E[2^|R|], E[2^|R|]=(1+p)^n, and E[2^(|R|−d(R))]=∑_{v in binary_dual_words H} p^(hammingNorm v), the weight enumerator of the dual code at p.
-/

theorem binary_erasure_rank_nullity_correlation {n : ℕ} (H : Submodule (ZMod 2) (Fin n → ZMod 2))
    (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    binary_subset_mean p (fun R => (2 : ℝ) ^ binary_erasure_rank H R) *
      binary_subset_mean p (fun R => (2 : ℝ) ^ (R.card - binary_erasure_rank H R)) ≤
      binary_subset_mean (n:=n) p (fun R => (2 : ℝ) ^ R.card) ∧
    binary_subset_mean (n:=n) p (fun R => (2 : ℝ) ^ R.card) = (1+p)^n ∧
    binary_subset_mean p (fun R => (2 : ℝ) ^ (R.card - binary_erasure_rank H R)) =
      ∑ v ∈ binary_dual_words H, p ^ hammingNorm v := by
  obtain ⟨a,b⟩ := binary_erasure_rank_nullity_product H p hp hu
  exact ⟨a,b,binary_erasure_nullity_enumerator H p⟩

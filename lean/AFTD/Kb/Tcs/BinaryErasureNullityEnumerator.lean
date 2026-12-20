import AFTD.Prelude
import AFTD.Kb.Tcs.BinaryErasureRank
import AFTD.Kb.Tcs.BinaryDualWords
import AFTD.Kb.Tcs.BinarySubsetMean
import AFTD.Kb.Tcs.BinaryErasureNullityCount

/-!
# binary_erasure_nullity_enumerator

Topic: information   Node: a5ccd567c36f

Provenance: helper lemma. PR-3003, arXiv:2612.27233, Lemma V.9 (Rank and nullity), equation (33). Proof step.

For any binary linear code H and any real p, the binary_subset_mean at p of 2^(|R|−binary_erasure_rank H R) equals the sum of p raised to the Hamming weight of v over v in binary_dual_words H.
-/

namespace EraseBits
open Finset
variable {n : ℕ}

lemma contains (p : ℝ) (S : Finset (Fin n)) :
    binary_subset_mean p (fun R => if S ⊆ R then 1 else 0) = p^S.card := by
  let f (i : Fin n) := if i ∈ S then 0 else 1-p
  have e := prod_add (fun _ : Fin n => p) f univ
  have a : (∏ i, (p + f i)) = p^S.card := by
    trans ∏ i : Fin n, if i ∈ S then p else 1
    · apply prod_congr rfl
      intro x _
      unfold f
      split <;> ring
    · simp [prod_ite_mem]
  rw [a,powerset_univ] at e
  rw [e]
  unfold binary_subset_mean
  apply sum_congr rfl
  intro R _
  rw [prod_const]
  by_cases sub : S ⊆ R
  · have t : (∏ x ∈ univ \ R, f x) = (1-p)^(n-R.card) := by
      rw [show n-R.card = (univ \ R).card by
        rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin],← prod_const]
      exact prod_congr rfl fun i hi => if_neg (fun h => (mem_sdiff.mp hi).2 (sub h))
    simp [sub,t]
  · obtain ⟨i,hi,ni⟩ := not_subset.mp sub
    have t : (∏ x ∈ univ \ R, f x) = 0 :=
      prod_eq_zero (mem_sdiff.mpr ⟨mem_univ i,ni⟩) (if_pos hi)
    simp [t,sub]
end EraseBits

theorem binary_erasure_nullity_enumerator {n : ℕ} (H : Submodule (ZMod 2) (Fin n → ZMod 2))
    (p : ℝ) :
    binary_subset_mean p (fun R => (2 : ℝ) ^ (R.card - binary_erasure_rank H R)) =
      ∑ v ∈ binary_dual_words H, p ^ hammingNorm v := by
  let s := fun v : Fin n → ZMod 2 => Finset.univ.filter (fun i => v i ≠ 0)
  have point (R : Finset (Fin n)) :
      (2 : ℝ)^(R.card-binary_erasure_rank H R) =
      ∑ v ∈ binary_dual_words H, if s v ⊆ R then (1:ℝ) else 0 := by
    rw [Finset.sum_boole]
    exact_mod_cast (binary_erasure_nullity_count H R).symm
  unfold binary_subset_mean
  simp_rw [point,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => EraseBits.contains p (s v)

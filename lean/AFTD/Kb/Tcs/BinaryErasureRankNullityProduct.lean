import AFTD.Prelude
import AFTD.Kb.Tcs.BinaryErasureRank
import AFTD.Kb.Tcs.BinarySubsetMean
import AFTD.Kb.Tcs.BinaryDualWords
import AFTD.Kb.Tcs.BinaryErasureRankMono
import AFTD.Kb.Tcs.BinaryErasureNullityCount

/-!
# binary_erasure_rank_nullity_product

Topic: information   Node: 3637a9ccfc4c

Provenance: helper lemma. PR-3003, arXiv:2612.27233, Lemma V.9 (Rank and nullity), equation (33). Proof step.

For any binary linear code H of length n and p in [0,1], let R retain each coordinate independently with probability p and let d(R) be binary_erasure_rank H R. The product of the means of 2^d(R) and 2^(|R|−d(R)) is at most the mean of 2^|R|, and this last mean equals (1+p)^n.
-/

namespace EraseBits
open Finset
variable {n : ℕ}

lemma moment (p z : ℝ) :
    binary_subset_mean (n:=n) p (fun R => z^R.card) = (p*z+(1-p))^n := by
  have e := prod_add (fun _ : Fin n => p*z) (fun _ => 1-p) univ
  simp only [prod_const,card_univ,Fintype.card_fin,powerset_univ,
    card_sdiff_of_subset (subset_univ _),mul_pow] at e
  rw [e]
  unfold binary_subset_mean
  apply sum_congr rfl
  intro s _
  ring
end EraseBits

theorem binary_erasure_rank_nullity_product {n : ℕ} (H : Submodule (ZMod 2) (Fin n → ZMod 2))
    (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    binary_subset_mean p (fun R => (2 : ℝ) ^ binary_erasure_rank H R) *
      binary_subset_mean p (fun R => (2 : ℝ) ^ (R.card - binary_erasure_rank H R)) ≤
      binary_subset_mean (n:=n) p (fun R => (2 : ℝ) ^ R.card) ∧
    binary_subset_mean (n:=n) p (fun R => (2 : ℝ) ^ R.card) = (1+p)^n := by
  let f := fun R => (2 : ℝ)^binary_erasure_rank H R
  let g := fun R : Finset (Fin n) => (2 : ℝ)^(R.card - binary_erasure_rank H R)
  let μ := fun R : Finset (Fin n) => p^R.card * (1-p)^(n-R.card)
  obtain ⟨le,mono⟩ := binary_erasure_rank_mono H
  have mf : Monotone f := fun _ _ sub => pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (mono sub)
  have mg : Monotone g := by
    intro R S rs
    have h : ((binary_dual_words H).filter fun v =>
      (Finset.univ.filter fun i => v i ≠ 0) ⊆ R) ⊆
        ((binary_dual_words H).filter fun v => (Finset.univ.filter fun i => v i ≠ 0) ⊆ S) := by
      intro v hv
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨a,b.trans rs⟩
    have count := Finset.card_le_card h
    rw [binary_erasure_nullity_count,binary_erasure_nullity_count] at count
    unfold g
    exact_mod_cast count
  have pos : 0 ≤ μ := by
    intro x
    change 0 ≤ p^x.card * (1-p)^(n-x.card)
    exact mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hu) _)
  have eq (R S : Finset (Fin n)) : μ R * μ S ≤ μ (R ⊓ S) * μ (R ⊔ S) := by
    change μ R * μ S ≤ μ (R ∩ S) * μ (R ∪ S)
    unfold μ
    rw [mul_mul_mul_comm,mul_mul_mul_comm (p^(_ ∩ _ : Finset (Fin n)).card),
      ← pow_add,← pow_add,← pow_add,← pow_add]
    have m (T : Finset (Fin n)) : T.card ≤ n := by simpa using Finset.card_le_univ T
    have e := Finset.card_inter_add_card_union R S
    have d : n - R.card + (n - S.card) = n - (R ∩ S).card + (n - (R ∪ S).card) := by
      have := m R
      have := m S
      have := m (R ∩ S)
      have := m (R ∪ S)
      omega
    rw [d,e]
  have norm : ∑ R, μ R = 1 := by
    simpa [μ,binary_subset_mean] using EraseBits.moment (n:=n) p 1
  have h := fkg f g μ pos (fun x => by change 0 ≤ f x; unfold f; positivity)
    (fun x => by change 0 ≤ g x; unfold g; positivity) mf mg eq
  have fg (R : Finset (Fin n)) : f R*g R = 2^R.card := by
    unfold f g
    rw [← pow_add,Nat.add_sub_of_le (le R)]
  simp_rw [norm,one_mul,fg] at h
  refine ⟨h,?_⟩
  rw [EraseBits.moment]
  congr 1
  ring

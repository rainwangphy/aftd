import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionOneMixed
import AFTD.Kb.Tcs.MatchingRetentionLabelCount
import AFTD.Kb.Tcs.MatchingRetentionStableRanks
import AFTD.Kb.Tcs.MatchingRetentionCubicBound
import AFTD.Kb.Tcs.BooleanAnalysisBoolCube
import AFTD.Kb.Tcs.BooleanAnalysisBooleanFunc
import AFTD.Kb.Tcs.BooleanAnalysisUniformWeight
import AFTD.Kb.Tcs.BooleanAnalysisExpect
import AFTD.Kb.Tcs.BooleanAnalysisFlipBit
import AFTD.Kb.Tcs.BooleanAnalysisFlipBitFlipBit
import AFTD.Kb.Tcs.BooleanAnalysisHasDegreeAtMost
import AFTD.Kb.Tcs.BooleanAnalysisParseval
import AFTD.Kb.Tcs.BooleanAnalysisTotalInfluence
import AFTD.Kb.Tcs.BooleanAnalysisChiS
import AFTD.Kb.Tcs.BooleanAnalysisChiSFlipBit
import AFTD.Kb.Tcs.BooleanAnalysisFourierCoeffEmpty
import AFTD.Kb.Tcs.BooleanAnalysisInfluence
import AFTD.Kb.Tcs.BooleanAnalysisFourierCoeff
import AFTD.Kb.Tcs.BooleanAnalysisInnerProduct
import AFTD.Kb.Tcs.KKLFourierCoeffLowDegreePart
import AFTD.Kb.Tcs.KKLLowDegreePart
import AFTD.Kb.Tcs.KKLTailFourierWeightBound
import AFTD.Kb.Tcs.BonamiBonamiExpect
import AFTD.Kb.Tcs.BonamiExpectSqNonneg

/-!
# matching_retention_log_cubic

Topic: combinatorics   Node: e6ddcc25f3a1

Provenance: original. Related work: IN-3305, OP-4566. Partial result on arXiv:1801.05471 Conjecture 3. Compare arXiv:2603.18948 Theorem 1.2. Uses the low-degree projection and fourth moment results in the TCSlib import. Experiment 90389 for the stable ranks used here.

On n positive vertices let a family of nonempty edges have matching number at most p, where p is positive. For every positive integer k satisfying k³9ᵏ p(p−1) ≤ 6n, the fraction of subsets containing p disjoint edges is at most the reciprocal of p+1+k(p³−p)/(12n). The parameter k can grow logarithmically in n/p².
-/

namespace Retain.Reserve
open BooleanAnalysis Finset

def mask {n : ℕ} (x : BoolCube n) : Finset (Fin n) :=
  univ.filter fun j => x j = true

lemma mem_mask {n : ℕ} (x : BoolCube n) (j : Fin n) :
    j ∈ mask x ↔ x j = true := by
  simp [mask]

lemma sum_mask (n : ℕ) (f : Finset (Fin n) → ℝ) :
    (∑ x : BoolCube n, f (mask x)) =
      ∑ X ∈ (univ : Finset (Fin n)).powerset, f X := by
  refine Finset.sum_bij' (fun x _ => mask x)
    (fun X _ j => decide (j ∈ X)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun x _ => mem_powerset.mpr (subset_univ _)
  · exact fun X _ => mem_univ _
  · intro x _
    funext j
    cases h : x j <;> simp [mem_mask, h]
  · intro X _
    ext j
    simp [mem_mask]

lemma scaled_expect (n : ℕ) (g : BooleanFunc n) :
    (2 : ℝ) ^ n * expect g = ∑ x : BoolCube n, g x := by
  unfold BooleanAnalysis.expect uniformWeight
  rw [← mul_assoc, ← mul_pow]
  norm_num

lemma expect_mask (n : ℕ) (f : Finset (Fin n) → ℝ) :
    (2 : ℝ) ^ n * expect (fun x : BoolCube n => f (mask x)) =
      ∑ X ∈ (univ : Finset (Fin n)).powerset, f X := by
  rw [scaled_expect]
  exact sum_mask n f

lemma mask_flip_cases {n : ℕ} (x : BoolCube n) (i : Fin n) :
    mask (flipBit x i) = (mask x).erase i ∨
      mask x = (mask (flipBit x i)).erase i := by
  have step (y : BoolCube n) (hy : y i = true) :
      mask (flipBit y i) = (mask y).erase i := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [mem_mask, flipBit, hy]
    · simp [mem_mask, flipBit, hj]
  cases hi : x i with
  | true => exact Or.inl (step x hi)
  | false =>
    right
    have hu : flipBit x i i = true := by simp [flipBit, hi]
    simpa only [flipBit_flipBit] using step (flipBit x i) hu

lemma influence_mask (n : ℕ) (f : Finset (Fin n) → ℝ) (i : Fin n) :
    (2 : ℝ) ^ n * influence i (fun x : BoolCube n => f (mask x)) =
      (1 / 2 : ℝ) * ∑ X ∈ (univ : Finset (Fin n)).powerset,
        (f X - f (X.erase i)) ^ 2 := by
  let d : BooleanFunc n := fun x => (f (mask x) - f (mask (flipBit x i))) ^ 2 / 4
  let g : BooleanFunc n := fun x => (f (mask x) - f ((mask x).erase i)) ^ 2
  have point (x : BoolCube n) : 4 * d x = g x + g (flipBit x i) := by
    dsimp only [d, g]
    rcases mask_flip_cases x i with h | h
    · rw [h, Finset.erase_idem]
      ring
    · rw [h, Finset.erase_idem]
      ring
  have shift : (∑ x : BoolCube n, g (flipBit x i)) = ∑ x : BoolCube n, g x := by
    exact Equiv.sum_comp (show BoolCube n ≃ BoolCube n from
      ⟨fun x => flipBit x i, fun x => flipBit x i,
        fun x => flipBit_flipBit x i, fun x => flipBit_flipBit x i⟩) g
  have hs : 4 * (∑ x : BoolCube n, d x) =
      ∑ x : BoolCube n, (g x + g (flipBit x i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => point x
  have hg : (∑ x : BoolCube n, g x) =
      ∑ X ∈ (univ : Finset (Fin n)).powerset, (f X - f (X.erase i)) ^ 2 :=
    sum_mask n (fun X => (f X - f (X.erase i)) ^ 2)
  rw [Finset.sum_add_distrib, shift, hg] at hs
  change (2 : ℝ) ^ n * expect d = _
  rw [scaled_expect]
  linarith only [hs]

lemma mask_derivative_sq (n : ℕ) (f : Finset (Fin n) → ℝ) (i : Fin n)
    (hd : ∀ X, f X - f (X.erase i) = 0 ∨ f X - f (X.erase i) = 1)
    (x : BoolCube n) :
    ((f (mask x) - f (mask (flipBit x i))) / 2) ^ 2 = 0 ∨
      ((f (mask x) - f (mask (flipBit x i))) / 2) ^ 2 = 1 / 4 := by
  have hs : ∃ X, (f (mask x) - f (mask (flipBit x i))) ^ 2 =
      (f X - f (X.erase i)) ^ 2 := by
    rcases mask_flip_cases x i with h | h
    · exact ⟨mask x, by rw [h]⟩
    · refine ⟨mask (flipBit x i), ?_⟩
      rw [h]
      ring
  obtain ⟨X, hx⟩ := hs
  rw [div_pow, hx]
  rcases hd X with h | h <;> rw [h] <;> norm_num

end Retain.Reserve

namespace Retain.Reserve

open BooleanAnalysis Finset

private lemma low_inner_sum {n : ℕ} (u g : BooleanFunc n) (k : ℕ) :
    expect (fun x => u x * KKL.lowDegreePart g k x) =
      ∑ S : Finset (Fin n), if S.card ≤ k then fourierCoeff g S * fourierCoeff u S else 0 := by
  classical
  unfold BooleanAnalysis.expect KKL.lowDegreePart
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : S.card ≤ k
  · simp only [if_pos h]
    rw [show fourierCoeff u S =
      uniformWeight n * ∑ x : BoolCube n, u x * chiS S x from rfl]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  · simp [h]

lemma low_inner_self {n : ℕ} (g : BooleanFunc n) (k : ℕ) :
    expect (fun x => g x * KKL.lowDegreePart g k x) =
      expect (fun x => KKL.lowDegreePart g k x ^ 2) := by
  simp only [pow_two, low_inner_sum]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : S.card ≤ k <;> simp [h, KKL.fourierCoeff_lowDegreePart]

private lemma low_expect_cs {n : ℕ} (u v : BooleanFunc n) :
    expect (fun x => u x * v x) ^ 2 ≤
      expect (fun x => u x ^ 2) * expect (fun x => v x ^ 2) := by
  unfold BooleanAnalysis.expect
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v)
    (sq_nonneg (uniformWeight n))).trans_eq (by ring)

lemma low_sparse {n : ℕ} (g : BooleanFunc n) (k : ℕ)
    (hg : ∀ x, g x ^ 2 = 0 ∨ g x ^ 2 = 1 / 4)
    (hk : (k : ℝ) ^ 2 * (9 : ℝ) ^ k * (4 * expect (fun x => g x ^ 2)) ≤ 1) :
    (k : ℝ) * expect (fun x => KKL.lowDegreePart g k x ^ 2) ≤
      expect (fun x => g x ^ 2) := by
  let φ := KKL.lowDegreePart g k
  let s : BooleanFunc n := fun x => 4 * g x ^ 2
  let A := expect (fun x => g x ^ 2)
  let B := expect (fun x => φ x ^ 2)
  let C := expect (fun x => s x * φ x ^ 2)
  have hA : 0 ≤ A := Bonami.expect_sq_nonneg g
  have hB : 0 ≤ B := Bonami.expect_sq_nonneg φ
  have hd : has_degree_at_most φ k := by
    intro S h
    by_contra hn
    apply h
    exact (KKL.fourierCoeff_lowDegreePart g k S).trans (if_neg hn)
  have hs : ∀ x, s x ^ 2 = s x := by
    intro x
    dsimp only [s]
    rcases hg x with h | h <;> norm_num [h]
  have hmask : ∀ x, g x * (s x * φ x) = g x * φ x := by
    intro x
    rcases hg x with h | h
    · simp [sq_eq_zero_iff.mp h]
    · dsimp only [s]
      rw [h]
      ring
  have hmass : expect s = 4 * A := by
    change uniformWeight n * (∑ x : BoolCube n, 4 * g x ^ 2) =
      4 * (uniformWeight n * ∑ x : BoolCube n, g x ^ 2)
    rw [← Finset.mul_sum]
    ring
  have hproj : expect (fun x => g x * φ x) = B := low_inner_self g k
  have hfirst : B ^ 2 ≤ A * C := by
    have h := low_expect_cs g (fun x => s x * φ x)
    simp only [hmask, hproj, mul_pow, hs] at h
    exact h
  have hsecond : C ^ 2 ≤ 4 * A * ((9 : ℝ) ^ k * B ^ 2) := by
    have hf : ∀ x, (φ x ^ 2) ^ 2 = φ x ^ 4 := fun x => by ring
    have h : C ^ 2 ≤ expect s * expect (fun x => φ x ^ 4) := by
      have hcs := low_expect_cs s (fun x => φ x ^ 2)
      simp only [hs, hf] at hcs
      exact hcs
    rw [hmass] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Bonami.bonami_expect k φ hd)
      (mul_nonneg (by norm_num) hA))
  have hcap : (k : ℝ) * C ≤ B := by
    apply le_of_sq_le_sq _ hB
    rw [mul_pow]
    calc
      _ ≤ (k : ℝ) ^ 2 * (4 * A * ((9 : ℝ) ^ k * B ^ 2)) :=
        mul_le_mul_of_nonneg_left hsecond (sq_nonneg _)
      _ = ((k : ℝ) ^ 2 * (9 : ℝ) ^ k * (4 * A)) * B ^ 2 := by ring
      _ ≤ 1 * B ^ 2 := mul_le_mul_of_nonneg_right hk (sq_nonneg _)
      _ = B ^ 2 := one_mul _
  change (k : ℝ) * B ≤ A
  rcases hB.eq_or_lt with hb | hb
  · rw [← hb, mul_zero]
    exact hA
  · apply le_of_mul_le_mul_right _ hb
    calc
      (k : ℝ) * B * B = (k : ℝ) * B ^ 2 := by ring
      _ ≤ (k : ℝ) * (A * C) := mul_le_mul_of_nonneg_left hfirst (Nat.cast_nonneg _)
      _ = A * ((k : ℝ) * C) := by ring
      _ ≤ A * B := mul_le_mul_of_nonneg_left hcap hA

end Retain.Reserve

namespace Retain.Reserve
open BooleanAnalysis Finset
variable {n : ℕ}

noncomputable def halfDiff (f : BooleanFunc n) (i : Fin n) : BooleanFunc n :=
  fun x => (f x - f (flipBit x i)) / 2

lemma half_weight (f : BooleanFunc n) (i : Fin n) :
    expect (fun x => (halfDiff f i x)^2) = influence i f := by
  unfold influence
  congr 1
  funext x
  unfold halfDiff
  ring

lemma half_coeff (f : BooleanFunc n) (i : Fin n) (S : Finset (Fin n)) :
    fourierCoeff (halfDiff f i) S = if i ∈ S then fourierCoeff f S else 0 := by
  let e : BoolCube n ≃ BoolCube n :=
    ⟨fun x => flipBit x i, fun x => flipBit x i,
      fun x => flipBit_flipBit x i,fun x => flipBit_flipBit x i⟩
  have perm := Equiv.sum_comp e (fun y => f y * chiS S (flipBit y i))
  change (∑ x, f (flipBit x i) * chiS S (flipBit (flipBit x i) i)) =
      ∑ y, f y * chiS S (flipBit y i) at perm
  simp only [flipBit_flipBit] at perm
  simp_rw [chiS_flipBit S _ i] at perm
  unfold BooleanAnalysis.fourierCoeff BooleanAnalysis.innerProduct BooleanAnalysis.expect halfDiff
  simp_rw [div_mul_eq_mul_div,sub_mul]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, perm]
  by_cases h : i ∈ S
  · simp only [h, if_true,mul_neg, sum_neg_distrib]
    ring
  · simp [h]

lemma centered_parseval (f : BooleanFunc n) :
    expect (fun x => (f x - expect f)^2) =
      ∑ S : Finset (Fin n), if S = ∅ then 0 else fourierCoeff f S ^ 2 := by
  let F := fun S : Finset (Fin n) => fourierCoeff f S ^ 2
  have h : (∑ S, F S) = (∑ S, if S = ∅ then 0 else F S) + (expect f)^2 := by
    have eq : (expect f)^2 = ∑ S, if S = ∅ then F S else 0 := by
      simp [F,fourierCoeff_empty]
    rw [eq, ← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    split_ifs <;> simp
  have p := parseval f
  change innerProduct f f = ∑ S, F S at p
  rw [h] at p
  have w : uniformWeight n * (Fintype.card (BoolCube n) : ℝ) = 1 := by
    simp [BoolCube, uniformWeight]
  have eq : expect (fun x => (f x - expect f)^2) =
      innerProduct f f - (expect f)^2 := by
    let m := expect f
    change uniformWeight n * (∑ x, (f x - m)^2) = _ - m^2
    simp_rw [show ∀ x, (f x - m)^2 = f x * f x - 2*m*f x + m^2 from fun x => by ring]
    rw [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum,sum_const,nsmul_eq_mul,card_univ]
    change _ = uniformWeight n * (∑ x, f x * f x) - m^2
    have a : uniformWeight n * (∑ x, f x) = m := rfl
    linear_combination m^2 * w - 2*m * a
  rw [eq,p,add_sub_cancel_right]

end Retain.Reserve
namespace Retain.Reserve
open BooleanAnalysis Finset
variable {n : ℕ}

lemma sparse_variance (f : BooleanFunc n) (k : ℕ) (hk : 0 < k)
    (hstep : ∀ i x, halfDiff f i x ^ 2 = 0 ∨ halfDiff f i x ^ 2 = 1 / 4)
    (hsmall : ∀ i, (k : ℝ)^2 * (9 : ℝ)^k * (4 * influence i f) ≤ 1) :
    (k : ℝ) * expect (fun x => (f x - expect f)^2) ≤ 2 * totalInfluence f := by
  let L (i : Fin n) (S : Finset (Fin n)) :=
    if S.card ≤ k ∧ i ∈ S then fourierCoeff f S ^ 2 else 0
  have small (i : Fin n) :
      (k : ℝ) * ∑ S, L i S ≤ influence i f := by
    have c := low_sparse (halfDiff f i) k (hstep i) (by rw [half_weight]; exact hsmall i)
    rw [half_weight] at c
    refine le_trans (le_of_eq ?_) c
    congr 1
    simp only [sq,low_inner_sum,half_coeff]
    refine sum_congr rfl (fun S _ => ?_)
    by_cases hs : S.card ≤ k <;> by_cases hi : i ∈ S <;>
      simp [L,hs,hi,KKL.fourierCoeff_lowDegreePart, half_coeff, sq]
  have low : (k : ℝ) * (∑ S, ∑ i, L i S) ≤ totalInfluence f := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact sum_le_sum fun i _ => small i
  have tail := (le_div_iff₀ (Nat.cast_pos.mpr hk : (0:ℝ) < k)).mp
    (KKL.tail_fourier_weight_bound f k hk)
  rw [mul_comm] at tail
  have cut : expect (fun x => (f x - expect f)^2) ≤
      (∑ S, ∑ i, L i S) +
      (∑ S : Finset (Fin n), if k < S.card then fourierCoeff f S ^ 2 else 0) := by
    rw [centered_parseval, ← sum_add_distrib]
    refine sum_le_sum (fun S _ => ?_)
    have z (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) : 0 ≤ L i S := by
      unfold L
      split <;> positivity
    by_cases h : k < S.card
    · rw [if_pos h]
      split
      · exact add_nonneg (sum_nonneg z) (sq_nonneg _)
      · exact le_add_of_nonneg_left (sum_nonneg z)
    rw [if_neg h,add_zero]
    split
    · exact sum_nonneg z
    next hs =>
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hs
      have e : L i S = fourierCoeff f S ^ 2 := if_pos ⟨not_lt.mp h,hi⟩
      exact e.ge.trans (single_le_sum z (mem_univ i))
  have h := mul_le_mul_of_nonneg_left cut (Nat.cast_nonneg (α := ℝ) k)
  rw [mul_add] at h
  rw [two_mul]
  exact h.trans (add_le_add low tail)

end Retain.Reserve
namespace Retain.Reserve
open BooleanAnalysis Finset
variable {n : ℕ}

lemma influence_summary {H : Finset (Finset (Fin n))} {p : ℕ}
    (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H univ (p+1)) (i : Fin n) :
    2 * (2:ℝ)^n * influence i (fun x => (clipped H p (mask x) : ℝ)) +
      (p+1 : ℝ) * total H univ p ≤ (2:ℝ)^n := by
  let f := fun X : Finset (Fin n) => (clipped H p X : ℝ)
  have b := energy_bound hne hp i
  rw [card_univ,Fintype.card_fin] at b
  have a := influence_mask n f i
  unfold f at a
  linarith only [a,b]

lemma high_influence {n k p d N I : ℝ} (hN : 0 < N)
    (hk : 0 < k) (hp : 1 ≤ p) (_hd : 0 ≤ d)
    (u : ℝ) (hu : 0 < u) (bound : k^3 * u * p * (p-1) ≤ 6 * n)
    (large : 1 < k^2 * u * (4 * I)) (cap : 2 * N * I + (p+1)*d ≤ N) :
    k * (p^3-p) * d ≤ 12 * n * (N-(p+1)*d) := by
  have hi : 0 ≤ I := by
    by_contra! h
    have := mul_neg_of_pos_of_neg (show 0 < k^2 * u by positivity)
      (show 4 * I < 0 by linarith)
    linarith only [large,this]
  have ha : (p+1)*d ≤ N := by
    exact le_trans (le_add_of_nonneg_left (by positivity)) cap
  have hb : N ≤ 2 * k^2 * u * (N-(p+1)*d) := by
    have l := mul_le_mul_of_nonneg_left large.le hN.le
    have c := mul_le_mul_of_nonneg_left (show 2*N*I ≤ N-(p+1)*d by linarith only [cap])
      (show 0 ≤ 2 * k^2 * u by positivity)
    linarith only [l,c]
  have hh : 0 ≤ p-1 := by linarith only [hp]
  calc
    _ = k * p * (p-1) * ((p+1)*d) := by ring
    _ ≤ k * p * (p-1) * (2 * k^2 * u * (N-(p+1)*d)) :=
      mul_le_mul_of_nonneg_left (ha.trans hb) (by positivity)
    _ = 2 * (k^3 * u * p * (p-1)) * (N-(p+1)*d) := by ring
    _ ≤ 12 * n * (N-(p+1)*d) := mul_le_mul_of_nonneg_right
      (by linarith only [bound]) (sub_nonneg.mpr ha)

end Retain.Reserve

open Finset BooleanAnalysis Retain Retain.Reserve in
theorem matching_retention_log_cubic {n : ℕ} (H : Finset (Finset (Fin n))) (p k : ℕ)
    (hn : 0 < n) (hp : 1 ≤ p) (hk : 0 < k)
    (bound : k^3 * 9^k * p * (p-1) ≤ 6*n)
    (hne : ∀ a ∈ H, a.Nonempty) (hmax : ¬ Pack H univ (p+1)) :
    (12 * n * (p+1) + k * p^3) * total H univ p ≤
      12 * n * 2^n + k * p * total H univ p := by
  let F := fun X : Finset (Fin n) => (clipped H p X : ℝ)
  let f : BooleanFunc n := fun x => F (mask x)
  let d := (total H univ p : ℝ)
  have summary (i : Fin n) :
      2 * (2:ℝ)^n * influence i f + (p+1 : ℝ) * d ≤ (2:ℝ)^n :=
    influence_summary hne hmax i
  have finish : (k:ℝ) * ((p:ℝ)^3-p) * d ≤ 12 * n * ((2:ℝ)^n - (p+1)*d) := by
    by_cases h : ∀ i, (k : ℝ)^2 * (9:ℝ)^k * (4 * influence i f) ≤ 1
    · have step : ∀ i x, halfDiff f i x ^ 2 = 0 ∨ halfDiff f i x ^ 2 = 1 / 4 := by
        intro i
        apply mask_derivative_sq n F i
        intro X
        have z := lose_one H X i
        have r : clipped H p X = clipped H p (X.erase i) ∨
            clipped H p X = clipped H p (X.erase i)+1 := by unfold clipped; omega
        unfold F
        rcases r with r|r <;> simp [r]
      have var := mul_le_mul_of_nonneg_left (sparse_variance f k hk step h)
        (show 0 ≤ (2:ℝ)^n by positivity)
      have all := sum_le_sum (s := univ) (fun i _ => summary i)
      rw [sum_add_distrib, ← Finset.mul_sum, sum_const, sum_const,
        nsmul_eq_mul, nsmul_eq_mul,card_univ,Fintype.card_fin] at all
      have b := spread hne hmax (⟨0,hn⟩ : Fin n) (BooleanAnalysis.expect f)
      rw [← expect_mask n (fun X => (F X - BooleanAnalysis.expect f)^2)] at b
      have c := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) k)
      unfold totalInfluence at var
      dsimp only [d,f,F] at c var all ⊢
      linarith only [c,var,all]
    · push Not at h
      obtain ⟨i,hi⟩ := h
      refine high_influence (n := n) (k := k) (p := p) (N := (2:ℝ)^n)
        (I := influence i f) (d := d) (by positivity) (by positivity)
        (by exact_mod_cast hp) (Nat.cast_nonneg _) ((9:ℝ)^k) (by positivity) ?_ hi (summary i)
      rw [show (p:ℝ)-1=((p-1:ℕ):ℝ) by rw [Nat.cast_sub hp];simp]
      exact_mod_cast bound
  have z : (12 * (n:ℝ) * (p+1) + (k:ℝ) * (p:ℝ)^3) * total H univ p ≤
      12 * n * (2:ℝ)^n + (k:ℝ) * p * total H univ p := by
    unfold d at finish
    linarith only [finish]
  exact_mod_cast z

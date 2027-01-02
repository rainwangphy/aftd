import AFTD.Prelude
import AFTD.Kb.Tcs.NotMaxSumMatchingDiametralBallsIntersect
import AFTD.Kb.Tcs.MaxSumMatchingDiametralDilation

/-!
# max_sum_matching_unique_dilation_threshold

Topic: combinatorics   Node: e9934200b902

Provenance: original. Related work: The second question in arXiv:2108.09795, Section 9.3 Problem 21, also arXiv:2506.13451 Open Problem 32 and arXiv:2612.49330 Section 1.1. The latter proves the normed plane case and reports the full maximum norm case. The upper estimate is related to the classical ball expansion inequality in On some covering and intersection properties in Minkowski spaces, Theorem 1. The matching-specific lower bound uses the separate heights in experiment 102418.

Let n be a natural number at least three and C a real number. The following universal property holds if and only if 2−2/n ≤ C. For every finite-dimensional real normed space E with dimension at least three, let p injectively label 2n points by Fin n times Bool. Pair the false and true labels of each first index. Assume that for every permutation of the labels the sum of the permuted pair lengths is at most the original sum, with strict inequality whenever some permuted pair has two different first indices. Then there is a point z whose distance to each original midpoint is at most C times half the corresponding original pair length.
-/

theorem max_sum_matching_unique_dilation_threshold (n : ℕ) (hn : 3 ≤ n) (C : ℝ) :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      3 ≤ Module.finrank ℝ E → ∀ p : Fin n × Bool → E, Function.Injective p →
      (∀ σ : Equiv.Perm (Fin n × Bool),
        (∑ i : Fin n, ‖p (σ (i,false)) - p (σ (i,true))‖) ≤
          (∑ i : Fin n, ‖p (i,false) - p (i,true)‖) ∧
        ((∃ i, (σ (i,false)).1 ≠ (σ (i,true)).1) →
          (∑ i : Fin n, ‖p (σ (i,false)) - p (σ (i,true))‖) <
            ∑ i : Fin n, ‖p (i,false) - p (i,true)‖)) →
      ∃ z : E, ∀ i, ‖z - (1/2 : ℝ) • (p (i,false) + p (i,true))‖ ≤
        C * (‖p (i,false) - p (i,true)‖ / 2)) ↔ 2 - 2 / (n : ℝ) ≤ C := by
  have hn' : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have np : (0 : ℝ) < n := by linarith
  have eq : 2 - 2 / (n : ℝ) ≤ C ↔ 2 * (n : ℝ) - 2 ≤ C * n := by
    rw [sub_le_comm, le_div_iff₀ np]
    constructor <;> intro h <;> linarith
  rw [eq]
  constructor
  · intro hall
    by_contra! bad
    obtain ⟨R,lo,hi,small⟩ : ∃ R : ℝ, (n : ℝ) < R ∧ R < 2 * (n : ℝ) - 2 ∧
        C * R < 2 * (n : ℝ) - 2 := by
      by_cases cp : 0 < C
      · have h : (n : ℝ) < min (2 * (n : ℝ) - 2) ((2 * (n : ℝ) - 2) / C) :=
          lt_min (by linarith) ((lt_div_iff₀ cp).mpr (by linarith))
        obtain ⟨R,lo,hi⟩ := exists_between h
        obtain ⟨s,t⟩ := lt_min_iff.mp hi
        exact ⟨R,lo,s,by linarith [(lt_div_iff₀ cp).mp t]⟩
      · obtain ⟨R,lo,hi⟩ := exists_between (show (n : ℝ) < 2 * (n : ℝ) - 2 by linarith)
        exact ⟨R,lo,hi,by linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt cp) (np.trans lo).le]⟩
    obtain ⟨E,g,v,fd,dim,p,inj,len,hmax,_,far,strict⟩ :=
      not_max_sum_matching_diametral_balls_intersect n (2*n-1) hn (by omega) R lo.le hi
    obtain ⟨z,hz⟩ := hall E (by omega) p inj
      (fun σ => ⟨hmax σ,strict le_rfl lo σ⟩)
    obtain ⟨i,hi'⟩ := far z
    specialize hz i
    rw [len] at hz
    linarith
  · intro h E g v fd _ p inj opt
    obtain ⟨z,hz⟩ := max_sum_matching_diametral_dilation E n (by omega) p inj
      (fun σ => (opt σ).1)
    refine ⟨z,fun i => ?_⟩
    apply le_of_mul_le_mul_left _ np
    linarith only [hz i,mul_le_mul_of_nonneg_right h (norm_nonneg (p (i,false) - p (i,true)))]

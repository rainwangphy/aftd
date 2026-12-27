import AFTD.Prelude
import AFTD.Kb.Tcs.PrefixTwoSparseFromEqualReweightings
import AFTD.Kb.Tcs.PrefixTwoSparseIntervalOfUniformPrefix
import AFTD.Kb.Tcs.PrefixTwoSparseFromOneSidedIntervals

/-!
# prefix_two_sparse_iff_equal_transfers

Topic: combinatorics   Node: 879c88ba155d

Provenance: original. Related work: IN-2935, OP-4561. Original. OP-4561, https://www.cs.toronto.edu/~nisarg/papers/prefix-beck-fiala.pdf §6. Compare https://arxiv.org/pdf/2202.02217 §4, Theorems 14 and 15, using transfers with different endpoint sizes, and https://arxiv.org/pdf/2608.13983 on weighted carpooling. The price and scale argument for converting the one-sided bound on equal transfers to unequal magnitudes is derived here.

The following two assertions are equivalent. First, there is an absolute real C such that for all natural d,n and all sequences of n real d-vectors with sum of absolute entries at most 1 and at most two nonzero entries per vector, there are signs ±1 giving every coordinate of every nonempty signed prefix sum absolute value at most C. Second, there is a nonnegative absolute real G such that for all d,n and sequences of n real d-vectors w(t) with entries of absolute value at most 1, with w(t,i)w(t,j) ≤ 0 for i≠j and with ∑ᵢ w(t,i)=0, there are signs ±1 making the sum in every coordinate over every half-open time interval [l,r), with natural endpoints, at most G.
-/

open Finset
set_option maxHeartbeats 1200000

theorem prefix_two_sparse_iff_equal_transfers :
    (∃ C : ℝ, ∀ (d n : ℕ) (v : Fin n → Fin d → ℝ),
      (∀ t, ∑ i, |v t i| ≤ 1) →
      (∀ t, (Finset.univ.filter (fun i => v t i ≠ 0)).card ≤ 2) →
      ∃ ε : Fin n → ℝ, (∀ t, ε t = 1 ∨ ε t = -1) ∧
        ∀ (k : Fin n) (i : Fin d),
          |∑ t ∈ Finset.univ.filter (fun t => t ≤ k), ε t * v t i| ≤ C) ↔
    (∃ G : ℝ, 0 ≤ G ∧ ∀ (d n : ℕ) (w : Fin n → Fin d → ℝ),
      (∀ t i, |w t i| ≤ 1) → (∀ t i j, i ≠ j → w t i * w t j ≤ 0) →
      (∀ t, ∑ i, w t i = 0) →
      ∃ s : Fin n → ℝ, (∀ t, s t = 1 ∨ s t = -1) ∧
        ∀ (l r : ℕ) (i : Fin d),
          (∑ t ∈ Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r),
            s t * w t i) ≤ G) := by
  classical
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨4*|C|,by positivity,?_⟩
    intro d n w hw hpair _
    let v := fun t i => w t i / 2
    have hs (t) : (univ.filter fun i => v t i ≠ 0).card ≤ 2 := by
      by_contra! h
      obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp h
      simp [v] at ha hb hc
      have hd : 0 < (w t a * w t b) * (w t a * w t c) := by
        exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (hpair t a b hab) (mul_ne_zero ha hb))
          (lt_of_le_of_ne (hpair t a c hac) (mul_ne_zero ha hc))
      rw [mul_mul_mul_comm] at hd
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _)
        (hpair t b c hbc))) hd
    have hn (t) : ∑ i, |v t i| ≤ 1 := by
      let S := univ.filter fun i => v t i ≠ 0
      calc
        _ = ∑ i ∈ S, |v t i| := by
          unfold S; rw [sum_filter]
          apply sum_congr rfl
          intro i _
          split
          · rfl
          · rename_i h
            simp at h
            simp [h]
        _ ≤ ∑ _i ∈ S, (1:ℝ)/2 := by
          apply sum_le_sum
          intro i _
          simp only [v,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
          linarith [hw t i]
        _ ≤ 1 := by
          have hh : (S.card:ℝ) ≤ 2 := by exact_mod_cast hs t
          rw [sum_const,nsmul_eq_mul]
          linarith
    obtain ⟨s,hss,hp⟩ := hC d n v hn hs
    refine ⟨s,hss,?_⟩
    intro l r i
    have hp' (k : ℕ) : |∑ t : Fin n, if t.val < k then s t * w t i else 0| ≤ 2*|C| := by
      by_cases hk : 0 < min k n
      · let j : Fin n := ⟨min k n - 1,by omega⟩
        have hiff (t : Fin n) : t.val < k ↔ t ≤ j := by
          simp only [j,Fin.le_def]
          omega
        have he : (∑ t : Fin n, if t.val < k then s t * w t i else 0) =
            2 * (∑ t ∈ univ.filter (fun t => t ≤ j), s t * v t i) := by
          rw [sum_filter,mul_sum]
          refine sum_congr rfl fun t _ => ?_
          simp only [hiff]
          split <;> simp [v] <;> ring
        rw [he, abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        exact mul_le_mul_of_nonneg_left ((hp j i).trans (le_abs_self _)) (by norm_num)
      · have hz (t : Fin n) : ¬ t.val < k := by omega
        simp [hz]
        <;> positivity
    have hi := prefix_two_sparse_interval_of_uniform_prefix (fun t => s t * w t i)
      (2*|C|) hp' l r
    exact (le_abs_self _).trans (hi.trans (by linarith))
  rintro ⟨G,hg,he⟩
  refine ⟨1 + 2 * (26 * (2*G+1)),?_⟩
  intro d n v hv hs
  refine prefix_two_sparse_from_one_sided_intervals d n _ ?_ v
    (fun t i => (single_le_sum (f := fun i => |v t i|) (fun j _ => abs_nonneg _)
      (mem_univ i)).trans (hv t)) hs
  intro u hu hpair
  refine prefix_two_sparse_from_equal_reweightings G hg u hu hpair ?_
  intro w hw hw0 hz hp
  refine he d n w hw ?_ hw0
  intro t i j hij
  by_cases hi : u t i = 0
  · simp [hz _ _ hi]
  by_cases hj : u t j = 0
  · simp [hz _ _ hj]
  have hlt : u t i * u t j < 0 := lt_of_le_of_ne (hpair _ _ _ hij) (mul_ne_zero hi hj)
  have hh := mul_nonneg (hp t i) (hp t j)
  rw [mul_mul_mul_comm] at hh
  exact nonpos_of_mul_nonneg_right hh hlt

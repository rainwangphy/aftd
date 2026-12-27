import AFTD.Prelude
import AFTD.Kb.Tcs.PrefixTwoSparseFromEqualReweightings

/-!
# prefix_two_sparse_star_equal_reduction

Topic: combinatorics   Node: 8d4f2a51e0a4

Provenance: helper lemma. IN-2935, OP-4561. Original reduction using prices for one-sided intervals as in https://arxiv.org/pdf/2202.02217 section 4.

For natural d,n fix the leaf e(t) in Fin d at each time in Fin n and real G ≥ 0. Assume that for every sequence of weights w(t) in [0,1/2] there are signs s(t) in {1,−1} such that all half-open time intervals [l,r) with natural endpoints have sum at most G both for the hub increments s(t)w(t) and for each leaf i with increment −s(t)w(t) at times e(t)=i and zero otherwise. For any two independent weight sequences a(t),b(t) in [0,1/2], there are signs giving all those interval bounds with 26(4G+1) instead of G for hub increments s(t)a(t) and leaf increments −s(t)b(t) on the indicated leaf.
-/

open Finset
set_option maxHeartbeats 1800000

theorem prefix_two_sparse_star_equal_reduction {d n : ℕ} (G : ℝ) (hg : 0 ≤ G)
    (e : Fin n → Fin d)
    (hequal : ∀ w : Fin n → ℝ, (∀ t, 0 ≤ w t ∧ w t ≤ 1/2) →
      ∃ s : Fin n → ℝ, (∀ t, s t = 1 ∨ s t = -1) ∧
        ∀ (l r : ℕ),
          (∑ t ∈ Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r), s t * w t) ≤ G ∧
          ∀ i : Fin d, (∑ t ∈ Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r),
            if e t = i then -(s t * w t) else 0) ≤ G)
    (a b : Fin n → ℝ) (h : ∀ t, (0 ≤ a t ∧ a t ≤ 1/2) ∧ (0 ≤ b t ∧ b t ≤ 1/2)) :
    ∃ s : Fin n → ℝ, (∀ t, s t = 1 ∨ s t = -1) ∧
      ∀ (l r : ℕ),
        (∑ t ∈ Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r), s t * a t) ≤ 26 * (4*G+1) ∧
        ∀ i : Fin d, (∑ t ∈ Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r),
          if e t = i then -(s t * b t) else 0) ≤ 26 * (4*G+1) := by
  classical
  let u (t : Fin n) (i : Fin (d+1)) :=
    if i = 0 then a t else if (e t).succ = i then -b t else 0
  have hu (t i) : |u t i| ≤ 1/2 := by
    obtain ⟨⟨ha,ha'⟩,hb,hb'⟩ := h t
    unfold u
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hp (t i j) (hij : i ≠ j) : u t i * u t j ≤ 0 := by
    obtain ⟨⟨ha,_⟩,hb,_⟩ := h t
    unfold u
    split_ifs <;> first | nlinarith | grind
  have he (w : Fin n → Fin (d+1) → ℝ) (hw : ∀ t i, |w t i| ≤ 1)
      (hw0 : ∀ t, ∑ i, w t i = 0) (hz : ∀ t i, u t i = 0 → w t i = 0)
      (hpos : ∀ t i, 0 ≤ u t i * w t i) :
      ∃ s : Fin n → ℝ, (∀ t, s t = 1 ∨ s t = -1) ∧
        ∀ (l r : ℕ) (i : Fin (d+1)),
          (∑ t ∈ Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r), s t * w t i) ≤ 2*G := by
    have hwp (t) : 0 ≤ w t 0 / 2 ∧ w t 0 / 2 ≤ 1/2 := by
      have h0 : 0 ≤ w t 0 := by
        by_cases ha : a t = 0
        · rw [hz t 0 (by simp [u,ha])]
        · have ht := hpos t 0
          simp only [u,if_true] at ht
          exact nonneg_of_mul_nonneg_right ht (lt_of_le_of_ne (h t).1.1 (Ne.symm ha))
      constructor <;> linarith [(le_abs_self _).trans (hw t 0)]
    have hwz (t) (i : Fin d) (hi : e t ≠ i) : w t i.succ = 0 := by
      exact hz t i.succ (by simp [u,hi])
    have heq (t) : w t (e t).succ = -w t 0 := by
      have ht := hw0 t
      rw [Fin.sum_univ_succ, sum_eq_single_of_mem (e t) (mem_univ _)
        (fun i _ hne => hwz t i (Ne.symm hne))] at ht
      linarith
    obtain ⟨s,hs,hr⟩ := hequal (fun t => w t 0 / 2) hwp
    refine ⟨s,hs,?_⟩
    intro l r i
    refine Fin.cases ?_ (fun j => ?_) i
    · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hr l r).1 (by norm_num : (0:ℝ) ≤ 2))
      rw [mul_sum]
      exact sum_congr rfl fun t _ => by ring
    · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ((hr l r).2 j) (by norm_num : (0:ℝ) ≤ 2))
      rw [mul_sum]
      refine sum_congr rfl fun t _ => ?_
      by_cases ht : e t = j
      · rw [if_pos ht, ← ht,heq]; ring
      · simp [ht,hwz t j ht]
  obtain ⟨s,hs,hbound⟩ := prefix_two_sparse_from_equal_reweightings (2*G)
    (by linarith) u hu hp he
  refine ⟨s,hs,?_⟩
  intro l r
  have hc : 26 * (2 * (2 * G) + 1) = 26 * (4 * G + 1) := by ring
  constructor
  · simpa [u,hc] using hbound l r 0
  intro i
  simpa [u,mul_ite,hc] using hbound l r i.succ

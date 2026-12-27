import AFTD.Prelude
import AFTD.Kb.Tcs.PrefixTwoSparsePriceDrift
import AFTD.Kb.Tcs.PrefixTwoSparseFractionalFromMasks
import AFTD.Kb.Tcs.PrefixTwoSparseWeightedScales

/-!
# prefix_two_sparse_from_equal_reweightings

Topic: combinatorics   Node: 86e768429505

Provenance: helper lemma. IN-2935, OP-4561. Original reduction using prices for one-sided intervals as in https://arxiv.org/pdf/2202.02217 section 4.

Fix natural d,n, a nonnegative real G and a real array u indexed by times t in Fin n and coordinates i in Fin d. Suppose |u(t,i)| ≤ 1/2 and each product u(t,i)u(t,j) for i≠j is nonpositive. Assume for every real w on the same indices with |w| ≤ 1, zero sum over coordinates at every time, w=0 wherever u=0 and uw ≥ 0 entrywise, there are signs ±1 per time giving sums at most G in every coordinate on every half-open interval [l,r) with natural endpoints. Then for u itself there are signs ±1 per time satisfying the same interval bounds with 26(2G+1) in place of G.
-/

set_option maxHeartbeats 1600000
open Finset

private theorem pbt_pick_level {d : ℕ} (v p : Fin d → ℝ)
    (hv : ∀ i, |v i| ≤ 1/2) (hp : ∀ i, 1 ≤ p i)
    (hpair : ∀ i j, i ≠ j → v i * v j ≤ 0) (hs : ∑ i, v i * p i = 0) :
    ∃ k : ℕ, (∀ i, v i ≠ 0 → (2:ℝ)^k ≤ p i) ∧
      ∀ i, |v i*p i| ≤ (2:ℝ)^k := by
  classical
  let S := univ.filter (fun i => v i ≠ 0)
  by_cases h : S.Nonempty
  · obtain ⟨i,hi,hmin⟩ := exists_min_image S p h
    have hvi : v i ≠ 0 := (mem_filter.mp hi).2
    obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (hp i) (show (1:ℝ) < 2 by norm_num)
    rw [pow_succ] at hk'
    refine ⟨k,fun j hj => hk.trans (hmin j (mem_filter.mpr ⟨mem_univ _,hj⟩)), ?_⟩
    let z := fun a => v a * p a
    have hz : z i ≠ 0 := mul_ne_zero hvi (by linarith [hp i] : p i ≠ 0)
    have hzi : |z i| ≤ (2:ℝ)^k := by
      dsimp only [z]
      rw [abs_mul,abs_of_pos (by linarith [hp i] : 0 < p i)]
      nlinarith [hp i,hv i]
    have hzz (j) (hj : i ≠ j) : z i * z j ≤ 0 := by
      dsimp only [z]
      rw [mul_mul_mul_comm]
      exact mul_nonpos_of_nonpos_of_nonneg (hpair _ _ hj)
        (mul_nonneg (by linarith [hp i]) (by linarith [hp j]))
    intro j
    change |z j| ≤ _
    by_cases hji : i = j
    · exact hji ▸ hzi
    have he : 0 ≤ z i * z i + z i * z j := by
      calc
        0 = ∑ a, z i * z a := by rw [← mul_sum]; change 0 = z i * ∑ a, v a * p a; rw [hs,mul_zero]
        _ ≤ ∑ a ∈ ({i,j} : Finset _), z i * z a := by
          rw [← sum_sdiff (subset_univ ({i,j} : Finset (Fin d)))]
          refine add_le_of_nonpos_left (sum_nonpos ?_)
          intro a ha
          exact hzz a (by intro he; simp [he] at ha)
        _ = _ := by rw [sum_pair hji]
    apply le_trans _ hzi
    apply le_of_mul_le_mul_left _ (abs_pos.mpr hz)
    rw [← abs_mul, ← abs_mul, abs_of_nonpos (hzz _ hji),
        abs_of_nonneg (mul_self_nonneg _)]
    linarith
  · refine ⟨0,fun j hj => (h ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩).elim,?_⟩
    intro j
    have hj : v j = 0 := by by_contra he; exact h ⟨j,mem_filter.mpr ⟨mem_univ _,he⟩⟩
    simp [hj]

theorem prefix_two_sparse_from_equal_reweightings {d n : ℕ}
    (G : ℝ) (hg : 0 ≤ G)
    (u : Fin n → Fin d → ℝ) (hu : ∀ t i, |u t i| ≤ 1/2)
    (hpairs : ∀ t i j, i ≠ j → u t i * u t j ≤ 0)
    (hequal : ∀ w : Fin n → Fin d → ℝ, (∀ t i, |w t i| ≤ 1) →
      (∀ t, ∑ i, w t i = 0) → (∀ t i, u t i = 0 → w t i = 0) →
      (∀ t i, 0 ≤ u t i * w t i) →
      ∃ s : Fin n → ℝ, (∀ t, s t = 1 ∨ s t = -1) ∧
        ∀ (l r : ℕ) (i : Fin d),
          (∑ t ∈ Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r),
            s t * w t i) ≤ G) :
    ∃ s : Fin n → ℝ, (∀ t, s t = 1 ∨ s t = -1) ∧
      ∀ (l r : ℕ) (i : Fin d),
        (∑ t ∈ Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r),
          s t * u t i) ≤ 26 * (2*G+1) := by
  classical
  let H := 2*G+1
  have hH : 1 ≤ H := by dsimp [H]; linarith
  obtain ⟨p,x,hp,hx,hs,hdr⟩ := prefix_two_sparse_price_drift u
    (fun t i => by linarith [hu t i]) hpairs (8*H) (by linarith)
  have hk (t : Fin n) : ∃ k : ℕ,
      |x t| ≠ 1 → (∀ i, u t i ≠ 0 → (2:ℝ)^k ≤ p t i) ∧
        ∀ i, |u t i*p t i| ≤ (2:ℝ)^k := by
    by_cases ht : |x t| = 1
    · exact ⟨0, fun h => (h ht).elim⟩
    obtain ⟨j,hj⟩ := pbt_pick_level (u t) (p t) (hu t) (hp t) (hpairs t) (hs t ht)
    exact ⟨j, fun _ => hj⟩
  choose k hk using hk
  let m := univ.sup k + 1
  let w (j : ℕ) (t : Fin n) (i : Fin d) :=
    if k t = j ∧ |x t| ≠ 1 then (u t i * p t i) / 2^j else 0
  have hw (j t i) : |w j t i| ≤ 1 := by
    unfold w
    split
    · rename_i h
      rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^j), div_le_one (by positivity), ← h.1]
      exact (hk t h.2).2 i
    · norm_num
  have masks (j : ℕ) (A : Finset (Fin n)) :
      ∃ s : Fin n → ℝ, (∀ t, s t = 1 ∨ s t = -1) ∧
        ∀ (l r : ℕ) (i : Fin d),
          (∑ t ∈ Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r),
            if t ∈ A then s t * w j t i else 0) ≤ G := by
    let v (t : Fin n) (i : Fin d) := if t ∈ A then w j t i else 0
    have hv (t i) : |v t i| ≤ 1 := by
      unfold v
      split
      · exact hw j t i
      · norm_num
    have hv0 (t) : ∑ i, v t i = 0 := by
      by_cases ht : t ∈ A ∧ k t = j ∧ |x t| ≠ 1
      · simp only [v,w,if_pos ht.1,if_pos ht.2,← sum_div,hs t ht.2.2,zero_div]
      · have hz : ∀ i, v t i = 0 := by
          intro i
          unfold v w
          split_ifs <;> tauto
        simp [hz]
    have hvz (t i) (h : u t i = 0) : v t i = 0 := by simp [v,w,h]
    have hvp (t i) : 0 ≤ u t i * v t i := by
      unfold v w
      split_ifs <;> try simp
      rw [← mul_div_assoc,← mul_assoc]
      exact div_nonneg (mul_nonneg (mul_self_nonneg _) (by linarith [hp t i])) (by positivity)
    simpa only [v, mul_ite,mul_zero] using hequal v hv hv0 hvz hvp
  choose y hy hfix hr using fun j =>
    prefix_two_sparse_fractional_from_masks G hg (w j) (hw j) (masks j) x hx
  let s (t) := y (k t) t
  refine ⟨s,fun t => hy (k t) t,?_⟩
  intro l r i
  let a := fun j t => (y j t - x t) * w j t i
  have hi := prefix_two_sparse_weighted_scales m (fun t => p t i) (fun t => hp t i)
    H (by linarith) a (fun j _ l r => hr j l r i) l r
  have hinc (t) : (∑ j ∈ range m, PBScale j (p t i) * a j t) =
      s t * u t i - x t * u t i := by
    have ht : k t ∈ range m := mem_range.mpr (Nat.lt_succ_of_le (le_sup (mem_univ t)))
    rw [sum_eq_single_of_mem (k t) ht]
    · by_cases hxt : |x t| = 1
      · simp [a,s,hfix _ t hxt]
      by_cases hui : u t i = 0
      · simp [a,w,hui]
      rw [PBScale_eq _ _ ((hk t hxt).1 i hui)]
      simp [s,a,w,hxt]
      have ht' : 0 < p t i := by linarith [hp t i]
      field_simp
    · intro j _ hj
      simp [a,w,Ne.symm hj]
  simp_rw [hinc] at hi
  rw [sum_sub_distrib] at hi
  have hd := hdr l r i
  change _ ≤ 26 * H
  linarith

import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeDiscountReserveEventually
import AFTD.Kb.Tcs.OddPrimeHeavyPrefix
import AFTD.Kb.Tcs.FiniteWeightCutoffPacking

/-!
# odd_prime_arbitrary_cutoff_groups

Topic: graphs   Node: f8877b9ee007

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Counts for unbounded disjoint families in the small-prime assignment.

There is an integer H ≥ 2 such that for every fixed B ≥ H there is a natural K with the following property for all sufficiently large n. Assign each odd prime r with r² < 2n to a smaller prime p with 2p² ≤ n. This can be done with both the reciprocal sum and the sum of r^(log(2)/log(2n)−1) in each group at most (1−1/max(H,p))/p, and with all sources of targets below B at most K.
-/

theorem odd_prime_arbitrary_cutoff_groups :
    ∃ H : ℕ, 2 ≤ H ∧ ∀ B : ℕ, H ≤ B → ∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
      let S := (Finset.range (2*n)).filter fun r => r.Prime ∧ 2 < r ∧ r*r < 2*n
      let w := fun r : ℕ => (r:ℝ) ^ (Real.log 2 / Real.log (2*n) - 1)
      let c := fun p : ℕ => (1 - 1/max (H:ℝ) (p:ℝ))/p
      ∃ a : ℕ → ℕ, (∀ r ∈ S, (a r).Prime ∧ 2*(a r)*(a r) ≤ n ∧ a r < r) ∧
        (∀ p ∈ S.image a, (∑ r ∈ S.filter (fun r => a r = p), w r) ≤ c p) ∧
        (∀ p ∈ S.image a, (∑ r ∈ S.filter (fun r => a r = p), 1/(r:ℝ)) ≤ c p) ∧
        ∀ r ∈ S, a r < B → r ≤ K := by
  obtain ⟨H,hH,N,hN⟩ := odd_prime_discount_reserve_eventually
  let ε := 1/((H:ℝ)+1)
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨H,hH,?_⟩
  intro B hB
  obtain ⟨K,hK⟩ := odd_prime_heavy_prefix B (hH.trans hB) ε he
  refine ⟨K,max N (K*K+1),?_⟩
  intro n hn S w c
  let J := (Finset.range (2*n)).filter fun p => p.Prime ∧ 2*p*p ≤ n
  have jp (p : ℕ) (h : p ∈ J) : 0 < p := (Finset.mem_filter.mp h).2.1.pos
  have wp (r : ℕ) (_ : r ∈ S) : 0 ≤ w r := by unfold w; positivity
  have low (r : ℕ) (hr : r ∈ S) : 1/(r:ℝ) ≤ w r := by
    have h1 : (1:ℝ) ≤ r := by exact_mod_cast (Finset.mem_filter.mp hr).2.1.one_lt.le
    have hlog : 0 ≤ Real.log 2 / Real.log (2*(n:ℝ)) :=
      div_nonneg (Real.log_nonneg (by norm_num))
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*n by omega)))
    unfold w
    rw [Real.rpow_sub_one (zero_lt_one.trans_le h1).ne']
    exact div_le_div_of_nonneg_right (Real.one_le_rpow h1 hlog) (Nat.cast_nonneg _)
  have cb (p : ℕ) (hp : p ∈ J) : 0 ≤ c p ∧ c p < 1/(p:ℝ) := by
    have big : 1 ≤ max (H:ℝ) (p:ℝ) :=
      le_trans (by exact_mod_cast (show 1 ≤ H by omega)) (le_max_left _ _)
    have pos := zero_lt_one.trans_le big
    have pp : (0:ℝ) < p := by exact_mod_cast jp p hp
    exact ⟨div_nonneg (sub_nonneg.mpr ((div_le_iff₀ pos).mpr (by rw [one_mul]; exact big))) pp.le,
      div_lt_div_of_pos_right (sub_lt_self _ (one_div_pos.mpr pos)) pp⟩
  have sm : (∑ p ∈ J.filter (fun p => p < B), c p) ≤ (B:ℝ) := by
    calc
      _ ≤ ∑ _p ∈ Finset.range B, (1:ℝ) := by
        refine le_trans (Finset.sum_le_sum (g:=fun _ => (1:ℝ)) ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg
            (fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2) (by intros; norm_num))
        intro p hp
        have hj := (Finset.mem_filter.mp hp).1
        exact (cb _ hj).2.le.trans (one_div_le_one_div_of_le zero_lt_one
          (show (1:ℝ) ≤ p by exact_mod_cast jp p hj) |>.trans (by norm_num))
      _ = _ := by simp
  obtain ⟨a,ha,ca,short⟩ := finite_weight_cutoff_packing S J w c B K ε he wp
    (fun p hp => (cb p hp).1) (hN n (by omega)) (sm.trans_lt (hK n (by omega)))
  have cap (p : ℕ) (hp : p ∈ S.image a) : (∑ r ∈ S.filter (fun r => a r = p), w r) ≤ c p := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp
    exact ca _ (ha _ hr)
  refine ⟨a,?_,cap,?_,short⟩
  · intro r hr
    obtain ⟨_,pr,size⟩ := Finset.mem_filter.mp (ha _ hr)
    refine ⟨pr,size,?_⟩
    have single : w r ≤ ∑ t ∈ S.filter (fun t => a t = a r), w t :=
      Finset.single_le_sum (fun t ht => wp _ (Finset.mem_filter.mp ht).1)
        (Finset.mem_filter.mpr ⟨hr,rfl⟩)
    have h := (low _ hr).trans (single.trans (ca _ (ha _ hr)))
    have lt := h.trans_lt (cb _ (ha _ hr)).2
    by_contra! hle
    exact lt.not_ge (one_div_le_one_div_of_le (by exact_mod_cast (Finset.mem_filter.mp hr).2.1.pos)
      (by exact_mod_cast hle))
  intro p hp
  exact le_trans (Finset.sum_le_sum fun t ht => low _ (Finset.mem_filter.mp ht).1) (cap p hp)

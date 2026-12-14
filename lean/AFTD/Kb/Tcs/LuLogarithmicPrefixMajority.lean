import AFTD.Prelude
import AFTD.Kb.Tcs.LuLogarithmicSplitLaw
import AFTD.Kb.Tcs.LuGrowingSplitMajority
import AFTD.Kb.Tcs.LuPrefixMonicMass
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuMarkedPrimeOneStep
import AFTD.Kb.Tcs.LuEdgeDivisorMean
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuPooledSurvivorCount
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuQuadraticSieveData

/-!
# lu_logarithmic_prefix_majority

Topic: graphs   Node: a5f6ba1034e9

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Corollary of lu_logarithmic_split_law for the prefix-majority route.

In any finite field of odd order q≥5, there are natural c≥1 and N such that for each n≥N nonzero in the field and 2≤r<n with q^(cr)≤n, the top prefix count at r is at least twice the lower prefix count.
-/

open LUGap in
theorem lu_logarithmic_prefix_majority {F : Type} [Field F] [Fintype F]
    (h2 : (2:F) ≠ 0) (hq : 5 ≤ Nat.card F) :
    ∃ c N : ℕ, 1 ≤ c ∧ ∀ n ≥ N, (n:F) ≠ 0 → ∀ r : ℕ, 2 ≤ r → r < n →
      Nat.card F^(c*r) ≤ n → 2*prefixPool F n r false ≤ prefixPool F n r true := by
  classical
  obtain ⟨c, N0, hc, hlaw⟩ := lu_logarithmic_split_law h2 hq
  refine ⟨c, max N0 3, hc, ?_⟩
  intro n hn hnF r hr2 hrn hpow
  have hnN0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have key : ∀ K : F, K ≠ 0 →
      2 * LUPoolGrowth.count n K (r - 1) ≤ 3 * LUPoolGrowth.count n K r := by
    intro K hK
    have hsplit_r := hlaw n hnN0 hnF r hpow K hK
    have hpow_rm1 : Nat.card F ^ (c * (r - 1)) ≤ n := by
      refine le_trans (Nat.pow_le_pow_right (by omega) ?_) hpow
      exact Nat.mul_le_mul_left c (Nat.sub_le r 1)
    have hsplit_rm1 := hlaw n hnN0 hnF (r - 1) hpow_rm1 K hK
    have conv : ∀ (i : ℕ),
        (∑ D ∈ LUPoly.mons F (LUMark.compressedWidth n),
            |((LUMark.cutRoots n K i D).card:ℝ) -
              ((Nat.card F - 1 : ℕ):ℝ)^i / (Nat.card F:ℝ)^i *
                LUMark.rootWeight n K (LUCount.c n) D| ≤
          ((Nat.card F - 1 : ℕ):ℝ)^i / (Nat.card F:ℝ)^i / 16 *
            (LUPoly.amount n K (LUCount.c n) (LUMark.compressedWidth n):ℝ)) →
        |(LUPoolGrowth.count n K i : ℝ) -
            LUPoolGrowth.density F i * (LUPoly.amount n K (LUCount.c n) (LUMark.compressedWidth n):ℝ)| ≤
          LUPoolGrowth.density F i / 16 *
            (LUPoly.amount n K (LUCount.c n) (LUMark.compressedWidth n):ℝ) := by
      intro i hsplit
      have hcount_eq : (LUPoolGrowth.count n K i : ℝ) =
          ∑ D ∈ LUPoly.mons F (LUMark.compressedWidth n), ((LUMark.cutRoots n K i D).card : ℝ) := by
        simp [LUPoolGrowth.count]
      have hsum_eq : (∑ D ∈ LUPoly.mons F (LUMark.compressedWidth n),
            LUMark.rootWeight n K (LUCount.c n) D)
          = (LUPoly.amount n K (LUCount.c n) (LUMark.compressedWidth n):ℝ) := by
        simp only [LUMark.rootWeight, LUPoly.rho, LUPoly.amount, Nat.cast_sum]
      have hmul : LUPoolGrowth.density F i *
          (LUPoly.amount n K (LUCount.c n) (LUMark.compressedWidth n):ℝ)
          = ∑ D ∈ LUPoly.mons F (LUMark.compressedWidth n),
              LUPoolGrowth.density F i * LUMark.rootWeight n K (LUCount.c n) D := by
        rw [← hsum_eq, Finset.mul_sum]
      rw [hcount_eq, hmul, ← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      simpa [LUPoolGrowth.density] using hsplit
    have hb_r := conv r hsplit_r
    have hb_rm1 := conv (r - 1) hsplit_rm1
    have hx1 : (LUPoolGrowth.count n K (r - 1) : ℝ) ≤
        (17/16) * (LUPoolGrowth.density F (r - 1) *
          (LUPoly.amount n K (LUCount.c n) (LUMark.compressedWidth n):ℝ)) := by
      have := (abs_le.mp hb_rm1).2
      linarith
    have hx2 : (15/16) * (LUPoolGrowth.density F r *
          (LUPoly.amount n K (LUCount.c n) (LUMark.compressedWidth n):ℝ)) ≤
        (LUPoolGrowth.count n K r : ℝ) := by
      have := (abs_le.mp hb_r).1
      linarith
    have hratio := LUPoolGrowth.ratio hq (r - 1)
    have hrw : r - 1 + 1 = r := by omega
    rw [hrw] at hratio
    have hd : LUPoolGrowth.density F (r - 1) ≤ (5/4) * LUPoolGrowth.density F r := by linarith
    have hd0 : (0:ℝ) ≤ LUPoolGrowth.density F r := by
      unfold LUPoolGrowth.density; positivity
    have hA0 : (0:ℝ) ≤ (LUPoly.amount n K (LUCount.c n) (LUMark.compressedWidth n):ℝ) := by positivity
    have hprod := mul_le_mul_of_nonneg_right hd hA0
    have hfin : 2 * (LUPoolGrowth.count n K (r - 1) : ℝ) ≤
        3 * (LUPoolGrowth.count n K r : ℝ) := by
      have hstep : (85/32) * (LUPoolGrowth.density F r *
            (LUPoly.amount n K (LUCount.c n) (LUMark.compressedWidth n):ℝ)) ≤
          (45/16) * (LUPoolGrowth.density F r *
            (LUPoly.amount n K (LUCount.c n) (LUMark.compressedWidth n):ℝ)) := by
        have hnn : (0:ℝ) ≤ LUPoolGrowth.density F r *
            (LUPoly.amount n K (LUCount.c n) (LUMark.compressedWidth n):ℝ) := mul_nonneg hd0 hA0
        linarith
      nlinarith [hx1, hx2, hprod, hstep]
    exact_mod_cast hfin
  have hmass_r : ∑ K ∈ (Finset.univ.erase (0:F)), LUPoolGrowth.count n K r
      = prefixPool F n r true := by
    have h := lu_prefix_monic_mass (F := F) h2 (n := n) hn3 r
    simpa [LUPoolGrowth.count] using h
  have hmass_rm1 : ∑ K ∈ (Finset.univ.erase (0:F)), LUPoolGrowth.count n K (r - 1)
      = prefixPool F n (r - 1) true := by
    have h := lu_prefix_monic_mass (F := F) h2 (n := n) hn3 (r - 1)
    simpa [LUPoolGrowth.count] using h
  have hbal_r := lu_pooled_prefix_balance (F := F) h2 (n := n) (j := r - 1) (by omega)
  have hbal_rm1 := lu_pooled_prefix_balance (F := F) h2 (n := n) (j := r - 2) (by omega)
  have hprev : prefixPool F n (r - 1) true = lu_pooled_survivor_count F n (r - 1) := by
    have := hbal_rm1.1
    simpa [show r - 2 + 1 = r - 1 from by omega] using this
  have hsum : prefixPool F n r true + prefixPool F n r false
      = lu_pooled_survivor_count F n (r - 1) := by
    have := hbal_r.2
    simpa [show r - 1 + 1 = r from by omega] using this
  have hrel : prefixPool F n r false + prefixPool F n r true
      = prefixPool F n (r - 1) true := by
    rw [add_comm, hsum, ← hprev]
  have htarget : 2 * prefixPool F n (r - 1) true ≤ 3 * prefixPool F n r true := by
    have hsummed : 2 * ∑ K ∈ (Finset.univ.erase (0:F)), LUPoolGrowth.count n K (r - 1)
        ≤ 3 * ∑ K ∈ (Finset.univ.erase (0:F)), LUPoolGrowth.count n K r := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum (fun K hK => key K (Finset.mem_erase.mp hK).1)
    rw [hmass_rm1, hmass_r] at hsummed
    exact hsummed
  omega

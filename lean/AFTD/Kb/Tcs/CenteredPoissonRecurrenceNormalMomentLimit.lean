import AFTD.Prelude

/-!
# centered_poisson_recurrence_normal_moment_limit

Topic: online_algorithms   Node: 92eb87525ba0

Provenance: helper lemma. Helper for the arbitrary-order quadrature argument for OP-3053, derived here.

The central Poisson moment recurrence at parameter k implies convergence of every fixed moment normalized by its corresponding power of sqrt(k) to the standard-normal moment recurrence.
-/

open Finset Filter Polynomial
open scoped Topology

theorem centered_poisson_recurrence_normal_moment_limit (M : ℕ → ℕ → ℝ)
    (mass : ∀ k, M k 0 = 1) (center : ∀ k, M k 1 = 0)
    (rec : ∀ k d, M k (d+2) = (k:ℝ) * ∑ j ∈ range (d+1), ((d+1).choose j : ℝ) * M k j)
    (G : ℕ → ℝ) (G0 : G 0 = 1) (G1 : G 1 = 0) (GS : ∀ d, G (d+2) = (d+1 : ℕ) * G d) :
    ∀ d, Tendsto (fun k : ℕ => M k d / (Real.sqrt (k:ℝ))^d) atTop (𝓝 (G d)) := by
  let A : ℕ → ℕ → ℝ := fun k d => M k d / (Real.sqrt (k:ℝ))^d
  have hmain : ∀ d, Tendsto (fun k : ℕ => A k d) atTop (𝓝 (G d)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      rcases d with _ | _ | n
      · -- d = 0
        simpa [A, mass, G0] using
          (tendsto_const_nhds : Tendsto (fun k : ℕ => (1:ℝ)) atTop (𝓝 1))
      · -- d = 1
        simpa [A, center, G1] using
          (tendsto_const_nhds : Tendsto (fun k : ℕ => (0:ℝ)) atTop (𝓝 0))
      · -- d = n + 2
        let f : ℕ → ℝ := fun k =>
          ∑ j ∈ range (n+1), ((n+1).choose j : ℝ) * (A k j / (Real.sqrt (k:ℝ))^(n-j))
        have hrecA : (fun k : ℕ => A k (n+2)) =ᶠ[atTop] f := by
          filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
          have hkpos : (0:ℝ) < k := by exact_mod_cast hk
          set s : ℝ := Real.sqrt (k:ℝ) with hs
          have hspos : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 hkpos
          have hsne : s ≠ 0 := ne_of_gt hspos
          have hksq : s^2 = (k:ℝ) := by rw [hs]; exact Real.sq_sqrt (le_of_lt hkpos)
          change A k (n+2) = ∑ j ∈ range (n+1), ((n+1).choose j : ℝ) * (A k j / s^(n-j))
          calc
            A k (n+2) = M k (n+2) / s^(n+2) := by simp [A, hs]
            _ = ((k:ℝ) * ∑ j ∈ range (n+1), ((n+1).choose j : ℝ) * M k j) / s^(n+2) := by rw [rec]
            _ = ∑ j ∈ range (n+1), ((n+1).choose j : ℝ) * (A k j / s^(n-j)) := by
              rw [Finset.mul_sum, Finset.sum_div]
              apply Finset.sum_congr rfl
              intro j hj
              have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hbase : ((k:ℝ) * M k j) / s^(n+2) = (M k j / s^j) / s^(n-j) := by
                field_simp [hsne, hksq]
                rw [← hksq]
                ring_nf
                rw [← pow_add]
                rw [show 2 + j = j + 2 by omega]
                rw [← pow_add]
                rw [← pow_add]
                rw [show 2 + n = n + 2 by omega]
                have hexp : j + 2 + (n - j) = n + 2 := by omega
                rw [hexp]
              calc
                ((k:ℝ) * (((n+1).choose j : ℝ) * M k j)) / s^(n+2)
                    = ((n+1).choose j : ℝ) * (((k:ℝ) * M k j) / s^(n+2)) := by ring
                _ = ((n+1).choose j : ℝ) * ((M k j / s^j) / s^(n-j)) := by rw [hbase]
                _ = ((n+1).choose j : ℝ) * (A k j / s^(n-j)) := by simp [A, hs]
        have hzero_sum : Tendsto
            (fun k : ℕ => ∑ j ∈ range n, ((n+1).choose j : ℝ) *
              (A k j / (Real.sqrt (k:ℝ))^(n-j))) atTop (𝓝 0) := by
          have hzero : Tendsto
              (fun k : ℕ => ∑ j ∈ range n, ((n+1).choose j : ℝ) *
                (A k j / (Real.sqrt (k:ℝ))^(n-j))) atTop (𝓝 (∑ j ∈ range n, (0:ℝ))) := by
            apply tendsto_finsetSum
            intro j hj
            have hjlt : j < n := Finset.mem_range.mp hj
            have hAj : Tendsto (fun k : ℕ => A k j) atTop (𝓝 (G j)) :=
              ih j (by omega)
            have hterm : Tendsto (fun k : ℕ => A k j / (Real.sqrt (k:ℝ))^(n-j)) atTop (𝓝 0) := by
              have hm : 0 < n - j := Nat.sub_pos_of_lt hjlt
              have hinv : Tendsto (fun k : ℕ => ((Real.sqrt (k:ℝ))⁻¹)^(n-j)) atTop (𝓝 0) := by
                have hsqrt : Tendsto (fun k : ℕ => Real.sqrt (k:ℝ)) atTop atTop :=
                  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
                have hinv0 : Tendsto (fun k : ℕ => (Real.sqrt (k:ℝ))⁻¹) atTop (𝓝 0) :=
                  tendsto_inv_atTop_zero.comp hsqrt
                have hpow := hinv0.pow (n-j)
                simpa [zero_pow, hm.ne'] using hpow
              have hprod : Tendsto
                  (fun k : ℕ => A k j * ((Real.sqrt (k:ℝ))⁻¹)^(n-j)) atTop (𝓝 0) := by
                simpa using hAj.mul hinv
              convert hprod using 1
              ext k
              rw [div_eq_mul_inv, inv_pow]
            simpa using hterm.const_mul ((n+1).choose j : ℝ)
          simpa using hzero
        have hn_term : Tendsto
            (fun k : ℕ => ((n+1).choose n : ℝ) *
              (A k n / (Real.sqrt (k:ℝ))^(n-n))) atTop (𝓝 (G (n+2))) := by
          have hn : Tendsto (fun k : ℕ => A k n) atTop (𝓝 (G n)) :=
            ih n (by omega)
          have hconst : Tendsto
              (fun k : ℕ => ((n+1).choose n : ℝ) * A k n) atTop
              (𝓝 (((n+1).choose n : ℝ) * G n)) :=
            hn.const_mul ((n+1).choose n : ℝ)
          have hchoose : ((n+1).choose n : ℝ) = ((n+1 : ℕ) : ℝ) := by
            norm_num [Nat.choose_succ_self_right]
          rw [hchoose]
          simpa [GS n] using hconst
        have hsum : Tendsto f atTop (𝓝 (G (n+2))) := by
          have hsplit := hzero_sum.add hn_term
          convert hsplit using 1
          · ext k
            simp [f, Finset.sum_range_succ]
          · simp
        exact Filter.Tendsto.congr' hrecA.symm hsum
  simpa [A] using hmain

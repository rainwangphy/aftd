import AFTD.Prelude
import AFTD.Kb.Physics.IsOneThreeGapBandwidthExcessChain
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.PerfectCradleUniformContrastExponentOne
import AFTD.Kb.Physics.SpringChainStiffness

/-!
# op_4046_perfect_cradle_full_budget_contrast_upper

Topic: classical_mechanics   Node: 61502cb9c478

Provenance: formalization of a published result. Source: OP-4046

There exists an absolute constant C > 0 such that for all natural numbers n ≥ 1, there exists a reflection-symmetric spring chain using only frequency gaps 1 and 3 with top frequency at most 3n and component contrast at most C.
-/

/-- Full budget s = n case of OP-4046: existence of a 1-3 gap chain with uniformly bounded contrast. -/
theorem op_4046_perfect_cradle_full_budget_contrast_upper :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∃ (m : Fin (n + 1) → ℝ) (k : Fin n → ℝ),
          is_one_three_gap_bandwidth_excess_chain n n m k ∧
          spring_chain_contrast m k ≤ C := by
  rcases perfect_cradle_uniform_contrast_exponent_one.1 with ⟨C0, hC0⟩
  refine ⟨|C0| + 2, by positivity, ?_⟩
  intro n hn
  have h3odd : Odd 3 := ⟨1, by norm_num⟩
  have h3le : 3 ≤ 3 := le_rfl
  obtain ⟨m, k, hodd, hcon⟩ := hC0 n 3 hn h3odd h3le
  refine ⟨m, k, ?_, ?_⟩
  · rcases hodd with ⟨hm, hk, hmrev, hkrev, ω, hω0, hdet, hgap⟩
    refine ⟨hm, hk, hmrev, hkrev, ω, hω0, hdet, ?_, ?_⟩
    · intro j
      rcases hgap j with ⟨t, htodd, htle, hdiff⟩
      rcases htodd with ⟨q, rfl⟩
      have hq : q = 0 ∨ q = 1 := by omega
      rcases hq with hq | hq
      · left
        simpa [hq] using hdiff
      · right
        simpa [hq] using hdiff
    · have htel : (∑ j : Fin n, (ω j.succ - ω j.castSucc)) = ω (Fin.last n) - ω 0 := by
        let F : ℕ → ℝ := fun i => if h : i < n + 1 then ω ⟨i, h⟩ else 0
        have hterm : ∀ j : Fin n,
            ω j.succ - ω j.castSucc = F (j.val + 1) - F j.val := by
          intro j
          have h1 : j.val < n + 1 := by omega
          have h2 : j.val + 1 < n + 1 := by omega
          have hs : j.succ = (⟨j.val + 1, h2⟩ : Fin (n + 1)) := by ext; rfl
          have hc : j.castSucc = (⟨j.val, h1⟩ : Fin (n + 1)) := by ext; rfl
          simp only [F, dif_pos h1, dif_pos h2]
          rw [hs, hc]
        calc
          (∑ j : Fin n, (ω j.succ - ω j.castSucc))
              = ∑ j : Fin n, (F (j.val + 1) - F j.val) := by
                  refine Finset.sum_congr rfl ?_
                  intro j _
                  exact hterm j
          _ = ∑ j ∈ Finset.range n, (F (j + 1) - F j) := by
                  exact Fin.sum_univ_eq_sum_range (fun i => F (i + 1) - F i) n
          _ = F n - F 0 := Finset.sum_range_sub F n
          _ = ω (Fin.last n) - ω 0 := by
                   have hnlt : n < n + 1 := Nat.lt_succ_self n
                   have h0lt : 0 < n + 1 := Nat.succ_pos n
                   have hlast : Fin.last n = (⟨n, hnlt⟩ : Fin (n + 1)) := by ext; rfl
                   have hzero : (0 : Fin (n + 1)) = (⟨0, h0lt⟩ : Fin (n + 1)) := by ext; rfl
                   simp only [F, dif_pos hnlt, dif_pos h0lt]
                   rw [hlast, hzero]
      have hsumle :
          (∑ j : Fin n, (ω j.succ - ω j.castSucc)) ≤ ∑ _j : Fin n, (3 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro j _
        rcases hgap j with ⟨t, _, htle, hdiff⟩
        rw [hdiff]
        exact_mod_cast htle
      have hconst : (∑ _j : Fin n, (3 : ℝ)) = (n : ℝ) * 3 := by simp
      have hω : ω (Fin.last n) ≤ (n : ℝ) * 3 := by
        have h := hsumle
        rw [hconst] at h
        rw [htel] at h
        linarith
      calc
        ω (Fin.last n) ≤ (n : ℝ) * 3 := hω
        _ = (n : ℝ) + 2 * (n : ℝ) := by ring
  · linarith [abs_nonneg C0, le_abs_self C0]

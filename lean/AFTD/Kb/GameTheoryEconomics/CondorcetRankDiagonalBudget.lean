import AFTD.Prelude

/-!
# condorcet_rank_diagonal_budget

Topic: social_choice   Node: a94db45c61d8

Provenance: helper lemma. OP-4157, IN-2610. Needed to bound the price after conditional replication of two shared inputs for condorcet_four_opposition_of_rank_calibration. See state/campaigns/condorcet_four_tools/direct_profiles.md and the dual estimate in experiments 75270 and 75273.

For a uniform n-bin grid with a breakpoint at .63, let the copied mass in each bin be at most the minimum of the uniform bin mass and the probability of that bin as the maximum of four independent uniforms. If the total copied mass mixed with a redraw of value one fifth reaches .501, the redraw fraction is at most .082 and unused copy capacity is at most .0266 minus .301 times that fraction.
-/

theorem condorcet_rank_diagonal_budget (n m : ℕ) (hm : m ≤ n)
    (h ρ : ℝ) (ph : 0 < h) (unit : (n:ℝ)*h=1) (cut : (m:ℝ)*h=63/100)
    (p : ℕ → ℝ) (hp : ∀ i < n, p i ≤ min h ((((i:ℝ)+1)*h)^4-((i:ℝ)*h)^4))
    (r : 0 ≤ ρ) (r' : ρ ≤ 1)
    (win : 501/1000 ≤ (1-ρ)*(∑ i ∈ Finset.range n, p i)+ρ/5) :
    ρ ≤ 82/1000 ∧ (∑ i ∈ Finset.range n,
      (min h ((((i:ℝ)+1)*h)^4-((i:ℝ)*h)^4) - p i)) ≤ 266/10000 - 301/1000*ρ := by
  have _ := ph
  have _ := r
  have hsplit : ∑ i ∈ Finset.range n, min h ((((i:ℝ)+1)*h)^4-((i:ℝ)*h)^4) =
      (∑ i ∈ Finset.range m, min h ((((i:ℝ)+1)*h)^4-((i:ℝ)*h)^4)) +
      (∑ i ∈ Finset.Ico m n, min h ((((i:ℝ)+1)*h)^4-((i:ℝ)*h)^4)) :=
    (Finset.sum_range_add_sum_Ico _ hm).symm
  have h1 : (∑ i ∈ Finset.range m, min h ((((i:ℝ)+1)*h)^4-((i:ℝ)*h)^4)) ≤ (63/100)^4 := by
    have hle : (∑ i ∈ Finset.range m, min h ((((i:ℝ)+1)*h)^4-((i:ℝ)*h)^4)) ≤
        ∑ i ∈ Finset.range m, ((((i:ℝ)+1)*h)^4-((i:ℝ)*h)^4) :=
      Finset.sum_le_sum (fun i _ => min_le_right _ _)
    refine hle.trans ?_
    have hg : ∀ i : ℕ, ((((i : ℝ) + 1) * h) ^ 4) - (((i : ℝ) * h) ^ 4) =
        ((((i + 1 : ℕ) : ℝ) * h) ^ 4) - (((i : ℝ) * h) ^ 4) := by
      intro i; push_cast; rfl
    simp_rw [hg]
    rw [Finset.sum_range_sub (fun i => (((i : ℝ) * h) ^ 4)) m]
    simp [cut]
  have h2 : (∑ i ∈ Finset.Ico m n, min h ((((i:ℝ)+1)*h)^4-((i:ℝ)*h)^4)) ≤ 37/100 := by
    have hle : (∑ i ∈ Finset.Ico m n, min h ((((i:ℝ)+1)*h)^4-((i:ℝ)*h)^4)) ≤
        ∑ i ∈ Finset.Ico m n, h :=
      Finset.sum_le_sum (fun i _ => min_le_left _ _)
    refine hle.trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hm, sub_mul, unit, cut]
    norm_num
  have hC : (∑ i ∈ Finset.range n, min h ((((i:ℝ)+1)*h)^4-((i:ℝ)*h)^4)) ≤ (63/100)^4 + 37/100 := by
    linarith [hsplit]
  have hS_le_C : (∑ i ∈ Finset.range n, p i) ≤
      ∑ i ∈ Finset.range n, min h ((((i:ℝ)+1)*h)^4-((i:ℝ)*h)^4) :=
    Finset.sum_le_sum (fun i hi => hp i (Finset.mem_range.mp hi))
  have hS : (∑ i ∈ Finset.range n, p i) ≤ (63/100)^4 + 37/100 :=
    hS_le_C.trans hC
  have h_rho : ρ ≤ 82/1000 := by
    have h_nonneg : 0 ≤ 1 - ρ := by linarith
    have h_mul : (1 - ρ) * (∑ i ∈ Finset.range n, p i) ≤ (1 - ρ) * ((63/100)^4 + 37/100) :=
      mul_le_mul_of_nonneg_left hS h_nonneg
    linarith
  refine ⟨h_rho, ?_⟩
  rw [Finset.sum_sub_distrib]
  have h_pos : 0 < 1 - ρ := by linarith
  have h_step : (1 - ρ) * (501/1000 + 301/1000 * ρ) ≤ (1 - ρ) * (∑ i ∈ Finset.range n, p i) := by
    have hsq : 0 ≤ 301/1000 * ρ ^ 2 := by positivity
    nlinarith
  have hS_lower : 501/1000 + 301/1000 * ρ ≤ ∑ i ∈ Finset.range n, p i :=
    le_of_mul_le_mul_left h_step h_pos
  linarith

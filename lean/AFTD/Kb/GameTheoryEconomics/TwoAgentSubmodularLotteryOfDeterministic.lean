import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsLotteryMmsFair
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# two_agent_submodular_lottery_of_deterministic

Topic: fair_division   Node: fcb75a09c1a3

Provenance: helper lemma. folklore

For two agents with arbitrary valuation functions over a finite set of items, if there exists a deterministic allocation giving each agent at least an α-fraction of her pairwise maximin share, then there exists an (α, α)-lottery MMS fair allocation.
-/

/-- A deterministic α-MMS allocation yields an (α, α)-lottery MMS allocation via the pure lottery. -/
theorem two_agent_submodular_lottery_of_deterministic
    {m : ℕ} (v : Fin 2 → Finset (Fin m) → ℝ) (α : ℝ)
    (hdet : ∃ σ : Fin m → Fin 2, ∀ i : Fin 2, α * pairwise_maximin_share (v i) Finset.univ ≤ v i (bundle_of σ i)) :
    is_lottery_mms_fair v α α := by
  obtain ⟨σ, hσ⟩ := hdet
  let p : (Fin m → Fin 2) → ℝ := Pi.single σ 1
  have hp : p ∈ stdSimplex ℝ (Fin m → Fin 2) := single_mem_stdSimplex ℝ σ
  refine ⟨p, hp, ?_, ?_⟩
  · intro σ' hpos i
    have hne : σ' = σ := by
      by_contra h
      have h0 : p σ' = 0 := Pi.single_eq_of_ne h 1
      rw [h0] at hpos
      exact lt_irrefl 0 hpos
    subst hne
    exact hσ i
  · intro i
    have hsum : ∑ σ' : Fin m → Fin 2, p σ' * v i (bundle_of σ' i)
        = v i (bundle_of σ i) := by
      rw [Finset.sum_eq_single σ]
      · simp [p]
      · intro b _ hb
        rw [show p b = 0 from Pi.single_eq_of_ne hb 1, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ σ) h
    rw [hsum]
    exact hσ i

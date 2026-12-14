import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainContrast

/-!
# spring_chain_contrast_le_iff

Topic: classical_mechanics   Node: b4cbabc5450c

Provenance: helper lemma. sanity lemma for the definition spring_chain_contrast (OP-3551)

For positive m : Fin (n + 1) → ℝ and positive k : Fin n → ℝ and every real r: spring_chain_contrast m k ≤ r if and only if m i ≤ r * m j for all i, j and k i ≤ r * k j for all i, j.
-/

theorem spring_chain_contrast_le_iff {n : ℕ} (m : Fin (n + 1) → ℝ) (k : Fin n → ℝ) (hm : ∀ i, 0 < m i) (hk : ∀ i, 0 < k i) (r : ℝ) :
    spring_chain_contrast m k ≤ r ↔ (∀ i j, m i ≤ r * m j) ∧ (∀ i j, k i ≤ r * k j) := by
  unfold spring_chain_contrast
  rw [max_le_iff]
  have hr : (∀ i j, m i ≤ r * m j) → 0 ≤ r := fun h => by
    have := h 0 0
    have h0 := hm 0
    by_contra hc
    nlinarith
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · have := (le_ciSup (Finite.bddAbove_range fun p : Fin (n + 1) × Fin (n + 1) => m p.1 / m p.2) (i, j)).trans h1
      exact (div_le_iff₀ (hm j)).1 this
    · have := (le_ciSup (Finite.bddAbove_range fun p : Fin n × Fin n => k p.1 / k p.2) (i, j)).trans h2
      exact (div_le_iff₀ (hk j)).1 this
  · rintro ⟨h1, h2⟩
    refine ⟨ciSup_le fun p => (div_le_iff₀ (hm p.2)).2 (h1 p.1 p.2), ?_⟩
    rcases isEmpty_or_nonempty (Fin n × Fin n) with he | hne
    · rw [Real.iSup_of_isEmpty]; exact hr h1
    · exact ciSup_le fun p => (div_le_iff₀ (hk p.2)).2 (h2 p.1 p.2)
